import { readFileSync } from 'node:fs';

function main() {
    const rows = readFileSync('input.txt', 'utf8').split('\n');
    const report = [];
    let fence = '';
    let lineno = 0;
    for (const line of rows) {
        const row = line.trim();
        lineno++;
        if (row.startsWith('@@ DOC ')) {
            report.push(row);
            fence = '';
            lineno = 0;
        } else if (fence) {
            if (row.startsWith(fence)) fence = '';
        } else if (row.startsWith('```')) {
            fence = '```';
        } else if (row.startsWith('~~~')) {
            fence = '~~~';
        } else if (row.startsWith('# ') || row.startsWith('## ') || row.startsWith('### ')) {
            report.push(lineno + '\t' + row);
        }
    }
    console.log(report.join('\n'));
}
main();
