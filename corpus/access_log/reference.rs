//! Access-log analysis for the internal API gateway.
//!
//! Lines look like:
//!   2026-11-10T12:00:03Z GET /api/users/42/orders 200 123ms user=alice
//!   2026-11-10T12:00:04Z POST /api/orders 500 2041ms
//!
//! Written the straightforward way: clarity first, no attention paid to speed.
//! (Copy of examples/messy/access_log.rs with vlab annotations added; code unchanged.)

use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogEntry {
    pub timestamp: String,
    pub method: String,
    pub path: String,
    pub status: u16,
    pub latency_ms: u32,
    pub user: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseError {
    WrongFieldCount,
    BadMethod,
    BadStatus,
    BadLatency,
    BadUser,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Summary {
    pub total: usize,
    pub errors: usize,
    pub avg_latency_ms: u32,
    pub slowest_path: Option<String>,
    pub requests_per_route: Vec<(String, usize)>,
}

const METHODS: [&str; 5] = ["GET", "POST", "PUT", "PATCH", "DELETE"];

/// @bound line 8
/// @example line "2026-11-10T12:00:03Z GET /api/users/42/orders 200 123ms user=alice"
/// @example line "2026-11-10T12:00:04Z POST /api/orders 500 2041ms"
/// @example line "2026-11-10T12:00:05Z DELETE /api/users/7 404 15ms user=bob"
/// @example line "2026-11-10T12:00:06Z PUT /api/items/12/price 201 88ms user=carol"
/// @example line "2026-11-10T12:00:07Z PATCH /health 503 3001ms"
/// @example line "2026-11-10T12:00:08Z GET /api/users/42 302 7ms user=alice"
pub fn parse_line(line: &str) -> Result<LogEntry, ParseError> {
    let parts: Vec<String> = line.trim().split(' ').map(|s| s.to_string()).collect();
    let parts: Vec<String> = parts.into_iter().filter(|s| !s.is_empty()).collect();
    if parts.len() != 5 && parts.len() != 6 {
        return Err(ParseError::WrongFieldCount);
    }

    let timestamp = parts[0].clone();

    let method = parts[1].clone();
    let mut known = false;
    for m in METHODS.iter() {
        if m.to_string() == method {
            known = true;
        }
    }
    if !known {
        return Err(ParseError::BadMethod);
    }

    let path = parts[2].clone();

    let status: u16 = match parts[3].parse() {
        Ok(s) => s,
        Err(_) => return Err(ParseError::BadStatus),
    };
    if status < 100 || status > 599 {
        return Err(ParseError::BadStatus);
    }

    let latency_text = parts[4].clone();
    if !latency_text.ends_with("ms") {
        return Err(ParseError::BadLatency);
    }
    let number = latency_text.replace("ms", "");
    let latency_ms: u32 = match number.parse() {
        Ok(n) => n,
        Err(_) => return Err(ParseError::BadLatency),
    };

    let mut user = None;
    if parts.len() == 6 {
        let field = parts[5].clone();
        if !field.starts_with("user=") {
            return Err(ParseError::BadUser);
        }
        let name = field.replace("user=", "");
        if name.is_empty() {
            return Err(ParseError::BadUser);
        }
        user = Some(name);
    }

    Ok(LogEntry { timestamp, method, path, status, latency_ms, user })
}

/// "/api/users/42/orders" -> "/api/users/:id/orders"
/// @bound path 3
/// @example path "/api/users/42/orders"
/// @example path "/api/orders"
/// @example path "/api/users/7"
/// @example path "/api/items/12/price"
/// @example path "/health"
pub fn normalize_path(path: &str) -> String {
    let segments: Vec<String> = path.split('/').map(|s| s.to_string()).collect();
    let mut out: Vec<String> = Vec::new();
    for seg in segments {
        let mut all_digits = !seg.is_empty();
        for c in seg.chars() {
            if !c.is_ascii_digit() {
                all_digits = false;
            }
        }
        if all_digits {
            out.push(":id".to_string());
        } else {
            out.push(seg.clone());
        }
    }
    out.join("/")
}

/// @unwind 8
pub fn status_class(status: u16) -> String {
    let first = status.to_string().chars().next().unwrap();
    format!("{}xx", first)
}

/// Proof model (not part of the original module): same result as `status_class` without
/// `to_string`/`format!`, which are expensive for Kani. vlab proves the two equal for every
/// u16 (`lemma_status_class`) and then uses this in place of `status_class` when proving its
/// callers.
/// @model_of status_class
fn status_class_model(status: u16) -> String {
    let mut s = status;
    while s >= 10 {
        s /= 10;
    }
    let mut out = String::new();
    out.push((b'0' + s as u8) as char);
    out.push_str("xx");
    out
}

/// @unwind 8
/// @bound entry.timestamp 1
/// @bound entry.method 1
/// @bound entry.path 1
/// @bound entry.user 1
pub fn is_error(entry: &LogEntry) -> bool {
    status_class(entry.status) == "5xx".to_string() || status_class(entry.status) == "4xx".to_string()
}

/// @bound lines 1 8
/// @example lines "2026-11-10T12:00:03Z GET /api/users/42/orders 200 123ms user=alice"
/// @example lines "2026-11-10T12:00:04Z POST /api/orders 500 2041ms"
/// @example lines "2026-11-10T12:00:05Z DELETE /api/users/7 404 15ms user=bob"
/// @example lines "2026-11-10T12:00:06Z PUT /api/items/12/price 201 88ms user=carol"
/// @example lines "2026-11-10T12:00:07Z PATCH /health 503 3001ms"
pub fn summarize(lines: &[&str]) -> Summary {
    let mut entries: Vec<LogEntry> = Vec::new();
    for line in lines {
        if let Ok(e) = parse_line(line) {
            entries.push(e.clone());
        }
    }

    let total = entries.len();

    let mut errors = 0;
    for e in entries.clone() {
        if is_error(&e) {
            errors += 1;
        }
    }

    let mut sum: u64 = 0;
    for e in entries.clone() {
        sum += e.latency_ms as u64;
    }
    let avg_latency_ms = if total == 0 { 0 } else { (sum / total as u64) as u32 };

    let mut sorted = entries.clone();
    sorted.sort_by(|a, b| b.latency_ms.cmp(&a.latency_ms));
    let slowest_path = if sorted.is_empty() { None } else { Some(normalize_path(&sorted[0].path)) };

    let mut counts: HashMap<String, usize> = HashMap::new();
    for e in entries.clone() {
        let route = format!("{} {}", e.method, normalize_path(&e.path));
        let c = counts.get(&route).cloned().unwrap_or(0);
        counts.insert(route.clone(), c + 1);
    }
    let mut requests_per_route: Vec<(String, usize)> = counts.into_iter().collect();
    requests_per_route.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));

    Summary { total, errors, avg_latency_ms, slowest_path, requests_per_route }
}

/// Users with at least `min_errors` failed requests, sorted by name.
/// @bound lines 1 8
/// @example lines "2026-11-10T12:00:03Z GET /api/users/42/orders 500 123ms user=alice"
/// @example lines "2026-11-10T12:00:04Z POST /api/orders 500 2041ms"
/// @example lines "2026-11-10T12:00:05Z DELETE /api/users/7 404 15ms user=bob"
/// @example lines "2026-11-10T12:00:06Z PUT /api/items/12/price 201 88ms user=carol"
/// @example lines "2026-11-10T12:00:07Z PATCH /health 503 3001ms user=alice"
pub fn users_with_errors(lines: &[&str], min_errors: usize) -> Vec<String> {
    let mut result: Vec<String> = Vec::new();
    let mut users: Vec<String> = Vec::new();
    for line in lines {
        if let Ok(e) = parse_line(line) {
            if let Some(u) = e.user.clone() {
                if !users.contains(&u) {
                    users.push(u);
                }
            }
        }
    }
    for u in users.clone() {
        let mut n = 0;
        for line in lines {
            if let Ok(e) = parse_line(line) {
                if e.user == Some(u.clone()) && is_error(&e) {
                    n += 1;
                }
            }
        }
        if n >= min_errors {
            result.push(u.clone());
        }
    }
    result.sort();
    result
}
