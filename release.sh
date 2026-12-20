#!/bin/sh
# Run before every commit: stamps the page with one version, so a browser can never mix files of two versions.
set -e
cd "$(dirname "$0")"
v=$(cat app.js live.js icons.js config.js sw.js vendor/*.js | sha256sum | cut -c1-10)
v="$v$(sed 's/?v=[0-9a-f]*//g' index.html | sha256sum | cut -c1-4)"
sed -i -E "s#(src=\"(vendor/supabase|config|live|icons|app)\.js)(\?v=[0-9a-f]*)?\"#\1?v=$v\"#g" index.html
printf %s "$v" > version.txt
echo "version $v"
