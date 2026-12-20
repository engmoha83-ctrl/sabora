// The app's own files: always checked with the server when there is a connection, from the last copy when there is not.
const C = 'sabora-2';
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil((async () => {
  for (const k of await caches.keys()) if (/^sabora-\d+$/.test(k) && k !== C) await caches.delete(k);   // not sabora-img: those are the lesson pictures
  await clients.claim();
})()));
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (e.request.method !== 'GET' || u.origin !== location.origin || u.pathname.endsWith('/version.txt')) return;
  e.respondWith((async () => {
    try {
      const r = await fetch(e.request.url, {cache: 'no-cache', credentials: 'same-origin'});
      if (r.ok && r.status === 200) { const k = r.clone(); e.waitUntil(caches.open(C).then(c => c.put(e.request.url, k))); }
      return r;
    } catch {
      const c = await caches.open(C);
      return (await c.match(e.request.url)) || (await c.match(e.request.url, {ignoreSearch: true})) || Response.error();
    }
  })());
});
