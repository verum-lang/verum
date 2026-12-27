function main() {
    let total = 0;
    let i = 1;
    while (i <= 50000) {
        let a = 65535, b = i;
        while (b > 0) {
            const r = a % b;
            a = b;
            b = r;
        }
        total += a;
        i++;
    }
    console.log(total);
}

main();
