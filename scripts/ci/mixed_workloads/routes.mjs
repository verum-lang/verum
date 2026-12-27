import { readFileSync } from 'node:fs';

function route(filename) {
    const parts = filename.split('/');
    if (parts.length < 3) return 'other';
    if (parts[0] === 'crates' && filename.endsWith('.rs')) {
        if (parts[2] === 'tests') return 'tests/' + parts[1];
        if (parts[2] === 'benches') return 'benches/' + parts[1];
        return 'rust/' + parts[1];
    }
    if (parts[0] === 'vcs' && parts[1] === 'specs' && filename.endsWith('.vr')) {
        return 'conformance/' + parts[2];
    }
    if ((parts[0] === 'core' || parts[0] === 'core-tests') && filename.endsWith('.vr')) {
        return 'library/' + parts[1];
    }
    if (parts[0] === 'docs' && filename.endsWith('.md')) return 'docs/' + parts[1];
    return 'other';
}

function main() {
    const rows = readFileSync('input.txt', 'utf8').split('\n');
    const counts = new Map();
    const names = [];
    for (const filename of rows) {
        if (filename) {
            const group = route(filename);
            const prev = counts.get(group) ?? 0;
            if (!prev) names.push(group);
            counts.set(group, prev + 1);
        }
    }
    const report = names.map(k => k + '\t' + counts.get(k));
    console.log(report.join('\n'));
}
main();
