# Отдельный клиент paid-domain

Режим `verum-paid-reader-domain/1` проверяет одну утверждённую рамку. До приёмки сверяют SHA-256 бинарника и пару `profile,checker` с внешней описью. Никакие прежние утверждения другого профиля не переносятся автоматически.

```sh
./paid-domain --identity
./paid-domain --freeze P.json "$PPIN"
./paid-domain --replay P.json "$PPIN" A.json "$PIN" SOURCE < E.json
```

PPIN и PIN — независимо закреплённые BLAKE3 точных байтов P и A соответственно. Конечный LF при его наличии входит в хеш. Каждый вход ограничен 1 МиБ. JSON требует все названные поля, включая явные null. Дубли, посторонние поля и позиционные массивы вместо объектов отвергаются. Хеши передаются 64 строчными шестнадцатеричными цифрами.

## До чтения

P содержит `profile`, `checker`, `context`, `prefix_end`, `expected`, `copies`, `predictions`, `support`. В `context` обязательны `pin` предложения GST, `owner`, `probe`, `fact`, `question`, `question_start` в единицах UTF-16, `synthesize` типа Bool. Поле `prefix_end` указывает начало первого слова строки с конечным знаком вопроса либо длину факта. Точная рамка `expected` задаёт строки `before` и `after`.

* `copies` — все физические копии по порядку, повторные слова не сворачиваются. Элемент имеет вид `{"address":{"start":22,"end":28},"signal":"[\"meadow\"]"}`.
* `predictions` — прогнозы всех живых миров в порядке публикации, например `{"id":"relative","signal":"[\"sol\"]"}`.
* `support` — по одной записи на прогноз в том же порядке, например `{"id":"relative","sites":[{"start":5,"end":8}]}`. Свидетельства относятся к словам в предложении. Подмена адресом целевого решения или позицией слова внутри ответа недопустима.

Все интервалы — полуоткрытые. Для предложения используются единицы UTF-16 от начала факта. Сверка закрытого профиля даёт `frozen`, без чтения stdin. Она не создаёт состояния на диске. Интегратор сохраняет PPIN до наблюдения.

## После записи

A содержит `profile`, `checker`, `goal={"prior_blake3":"…"}` со значением PPIN и `suffix`. Последний содержит тот же `context`, `source_blake3` всего SOURCE, `rule="ascii-lower-word-json/1"`, `raw_utf16`, `frame`, `observation_utf16`, `signal`, `observed_sha256`, `source_pin_sha256`. E содержит `context`, `record`, `raw_bytes`, `observation_bytes`, `signal`. Для записи `{"kind":"received","reply":"Wait. MEADOW."}` сырые интервалы охватывают весь ответ от конца вопроса, адрес наблюдения выделяет слово внутри ответа. Все адреса в A и E абсолютны от начала SOURCE, соответственно в UTF-16 и байтах UTF-8. Квитанции — SHA-256 компактного UTF-8 JSON без конечного LF для массивов `[pin,probe,reply]` и `["gst.paid-source/1",observed_sha256,owner,text,question_start,synthesize]`, где text — полный SOURCE.

Код 0 в replay означает `measured` с массивом `sites` физических позиций и `survivors` индексов прогнозов от нуля либо `unmeasured` с `basis=no_copy` и `prediction_status=unchanged`. Пустые `survivors` при измерении дают `all_refuted`. Код 1 даёт `unknown`, `stage` и `reason`. Переход к следующему входу прекращается при отказе. Плохая граница даёт `prefix_end_mismatch`, ошибка адресов копий — `invalid_inventory`, подмена свидетеля — `invalid_support` с индексом `prediction`. Без проекции, в том числе при loss и отсутствии записи, применяется `no_projection`. Код 2 или обрыв исключают интерпретацию результата. Даже при успехе сохраняются `decision=null`, `execution=not_checked`, `payment=not_checked`.

## Синтетические контроли

```sh
node vectors.mjs identity.json output /absolute/path/to/@noble/hashes/blake3.js
```

Генератор создаёт по одному набору P, PPIN, A, PIN, SOURCE, E на каталог и общую опись `expected.json` с ожидаемыми полями. Он пересчитывает все внешние отпечатки, включая варианты с заведомо неправильными адресами. Контекст предложения использует синтетический идентификатор. Это контроль протокола и локальной модели, без запуска GST. Границы описаны в [контракте библиотеки](contract.md).

## Проверка поставки

Для сборки из исходников в корне Verum используются `cargo build -p verum_proof --example paid-domain --locked -j1` и `cargo test -p verum_proof --test paid_domain --locked -j1`. Инструмент поставляется отдельно от CLI Verum и предыдущего `paid-replay`.

В каталоге комплекта ниже `NOBLE` — абсолютный путь к локальному `@noble/hashes` 2.4.0, файлу `blake3.js`. Рецензент получает `BIN_SHA` отдельно от самого комплекта. Для генерации собственного набора нужно сначала сохранить `./paid-domain --identity > identity.json` и выбрать новый каталог для генератора. Предоставленный набор `output` повторной генерации не требует.

```sh
python3 -IB review.py ./paid-domain output "$NOBLE" --sha256 "$BIN_SHA" > repeated.json
cmp review.json repeated.json
```

`review.py` пересчитывает 64 отпечатка на 16 входах и сверяет полные ответы, коды выхода и структуру 37 вызовов. В число проверок входят подмена ранее закреплённой описи в двух режимах, замена утверждения и замена источника. Этот результат охватывает входы комплекта. Полноту внешнего набора читателей и момент фиксации их прогнозов контролирует интегратор.
