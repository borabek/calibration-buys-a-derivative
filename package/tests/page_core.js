// node package/tests/page_core.js table.csv factor: the calculation of the page on a table with the columns region, sick, scores
const fs = require('fs'), path = require('path'), html = fs.readFileSync(path.join(__dirname, '..', 'src', 'blendaudit', 'page.html'), 'utf8'), m = { exports: {} };
new Function('module', html.match(/<script id="core">([\s\S]*?)<\/script>/)[1])(m);
const [h, ...r] = fs.readFileSync(process.argv[2], 'utf8').trim().split(/\r?\n/).map(l => l.split(',')), S = {}; for (let k = 2; k < h.length; k++) S[h[k]] = r.map(x => +x[k]);
const R = m.exports.compare(r.map(x => +x[1]), r.map(x => x[0]), S, +process.argv[3]); console.log(JSON.stringify({ auroc: R.auroc, runs: R.runs.map(x => [x.A, x.B, x.today, x.win, x.bound]) }));
