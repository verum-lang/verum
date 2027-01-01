# Приёмка одной функции Bool с внешней целью

Пример Cargo `formal-bool` работает одним процессом на вызов. Только во время независимого повтора он вызывает отдельный `verum-proof` с функцией Cargo `process`. Общий CLI и регистрация исходных профилей остаются прежними.

Принимающая сторона заранее закрепляет исполняемый файл примера, имя функции, SHA-256 байтов исходного текста `S`, отдельно построенный закрытый тип и SHA-256 его файла `T`, неизменяемый путь к проверяющему и его SHA-256 `W`. Все хеши задаются строчными шестнадцатеричными цифрами. Из пакета поставщика эти значения брать нельзя.

Стандартный ввод во всех режимах принимает объект JSON `SourceRequest` из трёх строковых полей `profile`, `declaration`, `source`. Верхний уровень запроса и суждения должен быть объектом с именованными полями. Позиционный массив в запросе даёт `invalid_request`, в строке суждения даёт `expected_one_judgment`. В `S` входят ровно UTF-8 байты значения `source` после декодирования JSON. Файл `goal.json` содержит один `verum_proof::proof_checker::Term`, в `T` входят все его байты с завершающим LF, если он есть. Внешний тип следует строить независимо от `Review`, `statement` и `claimed_type` поставщика.

## Независимые входы

В пустом рабочем каталоге этот фрагмент на Python 3 создаёт две пары запросов и целей без запуска Verum. У функции `join_check` постусловие требует `(a || b) && c`. Для `drop` тело возвращает только `c`. После связывания результата его индекс равен 0, индексы аргументов сдвигаются на единицу. Внешний `Let` связывает предикат, а три `Pi` охватывают восемь входов.

```sh
python3 -IB - <<'PY'
import hashlib, json
from pathlib import Path

def pack(value):
    return (json.dumps(value, separators=(",", ":")) + "\n").encode()

def digest(data):
    return hashlib.sha256(data).hexdigest()

B = {"Data": {"name": "verum-source-finite/1:Bool",
              "level": {"Concrete": 0}, "constructors": [[], []]}}
def var(i):
    return {"Var": i}
def let(x, y):
    return {"Let": {"value": x, "body": y}}
def choose(x, y, z):
    return {"Induct": {"scrutinee": x, "motive": {"Lam": [B, B]}, "cases": [z, y]}}

F, T = [{"Construct": {"data": B, "constructor": i, "args": []}} for i in (0, 1)]
def rule(offset):
    c, b, a = (var(offset + i) for i in range(3))
    return choose(choose(a, T, b), c, F)

def goal(body):
    rhs = rule(1)
    eq = choose(var(0), rhs, choose(rhs, F, T))
    predicate = choose(T, let(body, choose(T, eq, F)), T)
    app = var(3)
    for i in (2, 1, 0):
        app = {"App": [app, var(i)]}
    conclusion = {"Id": {"ty": B, "lhs": app, "rhs": T}}
    for _ in range(3):
        predicate = {"Lam": [B, predicate]}
        conclusion = {"Pi": [B, conclusion]}
    return let(predicate, conclusion)

for tag, expression, body in [("ok", "(a || b) && c", rule(0)), ("drop", "c", var(0))]:
    source = ("@verify(formal)\nfn join_check(a: Bool, b: Bool, c: Bool) -> Bool\n"
              "    ensures (result) == ((a || b) && c)\n{ " + expression + " }")
    request = {"profile": "verum-source-formal-bool/1", "declaration": "join_check",
               "source": source}
    target = pack(goal(body))
    Path(tag + ".request.json").write_bytes(pack(request))
    Path(tag + ".goal.json").write_bytes(target)
    print(tag, digest(source.encode()), digest(target))
PY
```

## Воспроизведение

Задайте `B` и `WORKER` как абсолютные пути к проверенным файлам `formal-bool` и `verum-proof`. Возьмите `W` из утверждённой описи. Хеши ниже относятся к входам из предыдущего фрагмента. Запуски подают по одному запросу, каждый раз проверяя имя, исходник, профиль, байты внешней цели и точное структурное равенство восстановленного типа.

```sh
set -eu
S=d0470881a073a5a5a0ae0358c4b0035b9ca368016e3451befd6819a91d0c485f
T=d09a6e9d8ab084e72c130e4c066a9c04a1615ecabba6a7951b9d9ff7cebb853a
D=ef9d21a9f56bf102d37cdc1967d67fa8728be536e211a90767cf5b4960219e76
U=8e8ccd2b00d514fe490221a7919c5343f889e527000d775874b8b3a32f6f1f6c
"$B" prepare join_check "$S" ok.goal.json "$T" < ok.request.json > ok.binding.json
"$B" prepare join_check "$D" drop.goal.json "$U" < drop.request.json > drop.binding.json
"$B" emit join_check "$S" ok.goal.json "$T" < ok.request.json > ok.proof.jsonl
"$B" emit join_check "$D" drop.goal.json "$U" < drop.request.json > drop.proof.jsonl
"$B" replay join_check "$S" ok.goal.json "$T" "$WORKER" "$W" ok.proof.jsonl < ok.request.json > ok.receipt.json
rc=0
"$B" replay join_check "$D" drop.goal.json "$U" "$WORKER" "$W" drop.proof.jsonl < drop.request.json > drop.receipt.json || rc=$?
test "$rc" -eq 1
```

`prepare` выдаёт одну строку привязки. `emit` формирует две строки с LF, точную привязку и нативное суждение. Код 0 этих операций означает готовность соответствующих данных. Только `replay` проверяет предъявленный вывод отдельным процессом. Он восстанавливает привязку заново до чтения пакета, проверяет обе записи типа и передаёт те же байты суждения процессу. SHA-256 каждой строки включает завершающий LF.

Ожидаются `native.outcome=accepted` и код 0 для `ok`, `native.outcome=rejected` и код 1 для `drop` при достаточном ресурсе. В обоих случаях проверьте `binding` против сохранённой описи, `binding_sha256`, `packet_sha256`, `judgment_sha256`, `worker_sha256`, фактическое наличие `native.worker.installed`. Отказ от доказательства сам по себе не опровергает функцию. Для `drop` при `a=false, b=false, c=true` постусловие требует false, а функция возвращает true. Этот пример не передаёт отдельного доказательства контрмодели.

## Отрицательные контроли

| Один изменённый вход в успешном повторе | Ожидаемый результат |
|---|---|
| Добавлен LF в значение `source`, сохранён `S` | 2, `source_mismatch` |
| Вместо `ok.goal.json` подан `drop.goal.json`, сохранён `T` | 2, `goal_mismatch` |
| Тот же перенос с собственным `U` при исходном `S` | 2, `statement_mismatch` до чтения пакета |
| Вместо `ok.proof.jsonl` подан `drop.proof.jsonl` | 2, `binding_mismatch` |
| Удалён последний LF из второго ряда | 2, `truncated` |
| При старом заголовке оба поля типа обёрнуты в прозрачный `Let`, терм прежний | 1, `native.diagnostic.code=projection_mismatch`, `native.worker=null` |
| Путь прежний, изменена цифра `W` | 2, `worker_mismatch` |

Ошибки входа или привязки возвращают код 2 и диагностику в stderr. При состоявшейся проверке смотрите `native.outcome` в JSON stdout. Код 1 означает отклонение суждения. Код 2 охватывает также `unsupported`, `inconclusive` и `resource_exhausted`. Оборванная запись или отсутствие квитанции не дают допуска.

## Границы

В профиле `verum-source-formal-bool/1` допустима одна функция `@verify(formal)` с аргументами и результатом Bool, без `requires`, с одной `ensures`, где `result` составляет ровно одну сторону равенства. Поддерживаются переменные, логические литералы, скобки, `!`, `&&`, `||`. Вложенные равенства, ветвление `if`, локальные объявления, вызовы и арифметика в этот профиль не входят. Действуют лимиты в 512 узлов и глубину 0…31 для выражений профиля, до 4096 листьев индукции (до 12 аргументов Bool), до 1 МиБ на запрос, цель и каждую строку пакета. Вложенность контейнеров файла цели ограничена 128. Превышение ограничения не доказывает ложность цели.

Обычный `replay` проверяет квитанцию с фактическими лимитами ОС. `replay-exact` требует также полного совпадения всех запрошенных ограничений для допуска. При невозможности обеспечить их заранее выдаётся `exact_os_limits_unavailable`. Хост ограничивает время внешней проверки. Ресурсы чтения, разбора источника и подготовки вывода ограничивает вызывающая сторона. Она защищает пути от замены, даже при проверке SHA-256 worker до и после повтора.

Профиль допускает другой корректный вывод для той же точной цели. Нативное суждение не удостоверяет автора, происхождение терма или неизменность среды. Связь с исходником зависит от независимой цели, заранее принятых байтов и реализации проверяемого преобразования. Проверка не охватывает кодогенерацию, исполнение бинарника или полный режим certified.

## Опровержение на заданном входе

Получатель сохраняет `SourceRequest`, имя, `S`, файл универсальной цели и `T` из прежней процедуры. Для нового исполняемого файла повторно закрепите его SHA-256 и идентификатор элаборатора. Он дополнительно задаёт полное присвоение `A` в порядке параметров функции. Это плоский JSON-массив значений `true` и `false` длиной до 512 байт. Для функции без параметров требуется явное `[]`. Порядок, число и значения элементов существенны. Пробелы JSON в аргументе `A` несущественны.

Команды ниже относятся к `drop` из первого примера. Вход `false,false,true` даёт результат true при требовании false.

```sh
A='[false,false,true]'
"$B" prepare-false join_check "$D" drop.goal.json "$U" "$A" < drop.request.json > point.binding.json
"$B" emit-false join_check "$D" drop.goal.json "$U" "$A" < drop.request.json > point.jsonl
"$B" replay-false join_check "$D" drop.goal.json "$U" "$A" "$WORKER" "$W" point.jsonl < drop.request.json > point.receipt.json
```

`Approved::false_at` получает аргументы у проверяющей стороны. Из предиката `P` в заранее утверждённом `Let` строится тип `Id(Bool, Let(P, Var(0)(A)), false)`. В теле связывания индекс 0 обозначает `P`. Аргументы применяются слева направо. Проверка не выполняет поиск, не читает присвоение из ответа и не требует предварительного отказа на универсальной цели.

В заголовке и квитанции `statement_sha256` по-прежнему относится к файлу универсальной цели. Объект `false_at` содержит `arguments` и собственное `statement_sha256` для компактной сериализации типа точки через `serde_json::to_writer` и один LF. На повторе этот заголовок восстанавливается до чтения пакета. Проверяйте режим, заголовок и отпечатки наравне с исходным примером. Вариант `replay-false-exact` требует полного совпадения лимитов для допуска.

Только успешный независимый `replay-false` или `replay-false-exact` удостоверяет нарушение в данной точке. Код 0 при `emit-false` означает выдачу кандидата `refl(false)`, в том числе для входа без нарушения. Его отказ не доказывает выполнение всего контракта. Сведения об исполнении скомпилированной функции и отдельные значения её результата этим суждением не удостоверяются.

Пропуск аргумента, неверный JSON и несовпадение арности дают код 2 и соответственно `missing_assignment`, `invalid_assignment`, `assignment_arity`. Перенос прежнего пакета на другую строку даёт `binding_mismatch`. Подмена суждения при правильном заголовке и другом корректном типе точки даёт `projection_mismatch` до worker. Например, при новом собственном пакете на `[true,false,true]` для `drop` кандидат опровержения отвергается ядром с `substitution/type_mismatch`.
