def route(filename):
    parts = filename.split('/')
    if len(parts) < 3:
        return 'other'
    if parts[0] == 'crates' and filename.endswith('.rs'):
        if parts[2] == 'tests':
            return 'tests/' + parts[1]
        if parts[2] == 'benches':
            return 'benches/' + parts[1]
        return 'rust/' + parts[1]
    if parts[0] == 'vcs' and parts[1] == 'specs' and filename.endswith('.vr'):
        return 'conformance/' + parts[2]
    if parts[0] in ('core', 'core-tests') and filename.endswith('.vr'):
        return 'library/' + parts[1]
    if parts[0] == 'docs' and filename.endswith('.md'):
        return 'docs/' + parts[1]
    return 'other'


def main():
    with open('input.txt', encoding='utf-8', newline='') as f:
        rows = f.read().split('\n')
    counts = {}
    names = []
    for filename in rows:
        if filename:
            group = route(filename)
            prev = counts.get(group, 0)
            if not prev:
                names.append(group)
            counts[group] = prev + 1
    report = [f'{k}\t{counts[k]}' for k in names]
    print('\n'.join(report))


if __name__ == '__main__':
    main()
