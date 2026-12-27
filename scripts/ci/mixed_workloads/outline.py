def main():
    with open('input.txt', encoding='utf-8', newline='') as f:
        rows = f.read().split('\n')
    report = []
    fence = ''
    lineno = 0
    for line in rows:
        row = line.strip()
        lineno += 1
        if row.startswith('@@ DOC '):
            report.append(row)
            fence = ''
            lineno = 0
        elif fence:
            if row.startswith(fence):
                fence = ''
        elif row.startswith('```'):
            fence = '```'
        elif row.startswith('~~~'):
            fence = '~~~'
        elif row.startswith(('# ', '## ', '### ')):
            report.append(f'{lineno}\t{row}')
    print('\n'.join(report))


if __name__ == '__main__':
    main()
