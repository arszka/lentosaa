// Cloudflare Workers: a read-only endpoint for the Finnish IFR pre-flight bulletin.
const bulletinUrl = "https://www.ais.fi/bulletins/efinen.htm";
const headers = {
  "Access-Control-Allow-Origin": "*",
  "Content-Type": "text/plain; charset=utf-8",
  "Cache-Control": "no-store",
  "X-Content-Type-Options": "nosniff",
};

export default {
  async fetch(request) {
    if (new URL(request.url).pathname !== "/pib") {
      return new Response("Not found", {status: 404, headers});
    }
    if (request.method !== "GET") {
      return new Response("GET only", {status: 405, headers: {...headers, Allow: "GET"}});
    }
    try {
      const source = await fetch(bulletinUrl, {
        cf: {cacheEverything: true, cacheTtlByStatus: {"200-299": 60, "400-599": 0}},
        signal: AbortSignal.timeout(8000),
      });
      if (!source.ok) throw new Error("PIB unavailable");
      const bytes = await source.arrayBuffer();
      if (bytes.byteLength > 4 * 1024 * 1024) throw new Error("Unexpected bulletin size");
      const markers = new TextDecoder().decode(bytes);
      if (!markers.includes("XEFIN_IFR_LONG") || !markers.includes("END OF PIB")) {
        throw new Error("Incomplete IFR bulletin");
      }
      return new Response(bytes, {headers: {...headers, "Content-Type": "text/plain; charset=windows-1252"}});
    } catch {
      return new Response("Fintrafficin PIB:tä ei saatu.", {status: 502, headers});
    }
  },
};
