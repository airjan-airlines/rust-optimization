/** Account-level API failures (no credits, invalid key, no access) that no retry can fix. */
export function isFatalApiError(e: unknown): boolean {
  const x = e as { status?: number; code?: string; message?: string };
  if (x?.status === 401 || x?.status === 403) return true;
  if (x?.code === "insufficient_quota") return true;
  return /no credits remaining|insufficient_quota|exceeded your current quota|incorrect api key|invalid api key/i.test(String(x?.message ?? ""));
}

/** Failures of the connection or the service, not of the model's answer: worth resending. */
export function isTransientApiError(e: unknown): boolean {
  const x = e as { status?: number; name?: string; message?: string; cause?: { code?: string } };
  if (isFatalApiError(e)) return false;
  if (x?.status === 408 || x?.status === 409 || x?.status === 429 || (x?.status ?? 0) >= 500) return true;
  if (/APIConnection(Timeout)?Error/.test(x?.name ?? "")) return true;
  if (/^(ECONNRESET|ETIMEDOUT|ENOTFOUND|EAI_AGAIN|ECONNREFUSED|UND_ERR_SOCKET)$/.test(x?.cause?.code ?? "")) return true;
  return /^terminated$|connection error|socket hang up|network|ECONNRESET|ETIMEDOUT|fetch failed|stream (ended|closed)/i.test(String(x?.message ?? ""));
}
