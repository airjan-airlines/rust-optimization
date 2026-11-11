/** Account-level API failures (no credits, invalid key, no access) that no retry can fix. */
export function isFatalApiError(e: unknown): boolean {
  const x = e as { status?: number; code?: string; message?: string };
  if (x?.status === 401 || x?.status === 403) return true;
  if (x?.code === "insufficient_quota") return true;
  return /no credits remaining|insufficient_quota|exceeded your current quota|incorrect api key|invalid api key/i.test(String(x?.message ?? ""));
}
