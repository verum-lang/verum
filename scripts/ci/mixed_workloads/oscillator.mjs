function main() {
    let x = 1.0, v = 0.0, total = 0.0;
    let i = 0;
    while (i < 100000) {
        v -= x * 0.003;
        x += v * 0.003;
        total += x * x;
        i++;
    }
    console.log(total);
}

main();
