use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F},
        Image, Sequence, Witness,
    },
    paid_embedding_anchor as a, paid_embedding_extension as x, paid_embedding_facts as f,
    paid_embedding_joint::{
        self as j,
        Coverage::{Covered, Split},
        Row,
    },
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{Slot, Submission},
    paid_provenance::renaming::Atom::{Literal as L, Variable as V},
    paid_suffix::Span,
};

fn pin(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

const fn span(start: usize, end: usize) -> Span {
    Span { start, end }
}
fn count(word: &str, n: usize, k: usize) -> Count<'_> {
    Count {
        word,
        total: n,
        selected: k,
    }
}
fn contact(side: usize, position: usize, query: Span, l: usize, r: usize) -> f::Contact {
    f::Contact {
        side,
        position,
        query,
        row: 0,
        mention: span(l, r),
    }
}

#[test]
fn one_eligible_row_does_not_prove_a_unique_assignment() {
    // Утверждённые файлы two-red. Последний LF входит в оба отпечатка.
    let plan_bytes = br#"{"axes":[["short","Who tags box?"],["long","Who tags red red lid?"]],"budget":10,"checker":"d235ae075325e775bafd78006a5a08006513ea64363a59db6acd06ef3c79be6a","closed":true,"id":7,"profile":"verum-ascii-embedding-extension/1"}
"#;
    let scope_bytes = br#"{"checker":"d235ae075325e775bafd78006a5a08006513ea64363a59db6acd06ef3c79be6a","closed":true,"counts":[[["Who",1,0],["tags",1,1],["box",1,1]],[["Who",1,0],["tags",1,1],["red",2,2],["lid",1,1]]],"embedding":[0,1,4],"expanded":["Who","tags","red","red",4],"id":7,"masks":[[1,2],[1,2,3,4]],"pattern":["Who","tags",2],"plan_blake3":"1aff04fd6e88083464b78f5a1958705e286f3966cb46c623f2f02509c64b8279","profile":"verum-ascii-embedding-extension/1","projected":[1,4]}
"#;
    let root = pin("a22b91505f10636584c6cd96f635de259600cf43dd254a4f63601d17720f67b0");
    let xp = pin("e7055d88f2c70a7853adc37e8326581647c2e37a8d3d0acf1fff1febd35bcd21");
    let ap = pin("0605af94376934c365d95289cc426c4a9e18d4107729bc265cba3405cd47c3be");
    let masks: [&[usize]; 2] = [&[1, 2], &[1, 2, 3, 4]];
    let plan = path::Plan {
        left: Sequence {
            owner: "short",
            text: "Who tags box?",
        },
        right: Sequence {
            owner: "long",
            text: "Who tags red red lid?",
        },
        relation: &[A, F, F, F, F, F, A, F, F, F, F, F, F, F, A],
        closed: true,
    };
    assert_eq!(plan.pin().unwrap(), root);
    let ext = x::Approval {
        slot: Slot {
            id: 7,
            ppin: pin("1aff04fd6e88083464b78f5a1958705e286f3966cb46c623f2f02509c64b8279"),
            spin: pin("3b42bd603a50b00398a738b2042b510c37cf7c6adea36ba24f94864d4c088cc8"),
            root,
            masks,
            budget: 10,
        },
        closed: true,
        embedding: &[0, 1, 4],
        projected: &[1, 4],
        pattern: &[L("Who"), L("tags"), V(2)],
        expanded: &[L("Who"), L("tags"), L("red"), L("red"), V(4)],
    };
    assert_eq!(ext.pin().unwrap(), xp);
    let selection = a::Approval {
        extension_pin: xp,
        slots: &[1, 2],
        pivot: 1,
    };
    assert_eq!(selection.pin().unwrap(), ap);
    let prior = f::Approval {
        anchor_pin: ap,
        sources: [
            f::Source {
                owner: "short",
                facts: "A tags box.",
                closed: true,
            },
            f::Source {
                owner: "long",
                facts: "B tags red red red lid lid.",
                closed: true,
            },
        ],
    };
    // Регистратор до чтения свидетельства сохраняет fp и jp независимо.
    let fp = prior.pin().unwrap();
    let jp = j::pin(fp);
    let mut split = prior;
    split.sources[1].facts = "B tags red red red. lid lid.";
    let split_fp = split.pin().unwrap();
    let split_jp = j::pin(split_fp);
    assert_ne!(jp, split_jp);

    // Свидетельство. Индексы и координаты заданы независимо от обоих проверяющих.
    let images = [
        Image {
            left: span(0, 3),
            right: span(0, 3),
        },
        Image {
            left: span(4, 8),
            right: span(4, 8),
        },
        Image {
            left: span(9, 12),
            right: span(17, 20),
        },
    ];
    let short = [count("Who", 1, 0), count("tags", 1, 1), count("box", 1, 1)];
    let long = [short[0], short[1], count("red", 2, 2), count("lid", 1, 1)];
    let item = Submission {
        id: 7,
        plan_bytes,
        scope_bytes,
        plan,
        scopes: [
            Scope {
                mask: masks[0],
                counts: &short,
                closed: true,
            },
            Scope {
                mask: masks[1],
                counts: &long,
                closed: true,
            },
        ],
        evidence: path::Evidence {
            pin: root,
            earliest: Witness::Full(&images),
            latest: Witness::Full(&images),
        },
    };
    let bindings = [
        a::Binding {
            positions: [1, 1],
            mask_ranks: [0, 0],
            image: images[1],
        },
        a::Binding {
            positions: [2, 4],
            mask_ranks: [1, 3],
            image: images[2],
        },
    ];
    let all = [
        contact(0, 1, span(4, 8), 2, 6),
        contact(0, 2, span(9, 12), 7, 10),
        contact(1, 1, span(4, 8), 2, 6),
        contact(1, 2, span(9, 12), 7, 10),
        contact(1, 2, span(9, 12), 11, 14),
        contact(1, 2, span(9, 12), 15, 18),
        contact(1, 3, span(13, 16), 7, 10),
        contact(1, 3, span(13, 16), 11, 14),
        contact(1, 3, span(13, 16), 15, 18),
        contact(1, 4, span(17, 20), 19, 22),
        contact(1, 4, span(17, 20), 23, 26),
    ];
    let facts = f::Evidence {
        pin: fp,
        closed: true,
        contacts: &all,
        anchor: a::Evidence {
            pin: ap,
            bindings: &bindings,
        },
    };
    let left = Row {
        side: 0,
        row: 0,
        event: span(0, 10),
        indices: &[0, 1],
    };
    let right = Row {
        side: 1,
        row: 0,
        event: span(0, 26),
        indices: &[2, 3, 7, 9],
    };
    let check = |rows: &[Row<'_>]| {
        j::verify(
            jp,
            prior,
            selection,
            ext,
            item,
            j::Evidence {
                pin: jp,
                closed: true,
                facts,
                rows,
            },
        )
    };
    let got = check(&[left, right]).unwrap();
    assert_eq!(got.coverage, [Covered(1), Covered(1)]);
    assert_eq!(got.facts.contacts, [2, 9]);
    assert_eq!(got.facts.pivot_mentions, [1, 2]);
    assert_eq!(got.facts.anchor.pivot, bindings[1]);
    assert_eq!(check(&[left]), Err(j::Error::Missing { side: 1, row: 0 }));
    for (indices, rank) in [
        (&[2, 3, 6, 9], 2),  // одно физическое red занято дважды
        (&[2, 4, 8, 9], 1),  // иная допустимая пара red
        (&[2, 3, 7, 10], 3), // другое вхождение lid
    ] {
        let changed = Row { indices, ..right };
        assert_eq!(
            check(&[left, changed]),
            Err(j::Error::Address { index: 1, rank })
        );
    }

    // Та же маска, но последние два контакта переместились на другую строку.
    let mut separated = all;
    for c in &mut separated[9..] {
        c.row = 1;
        c.mention.start += 1;
        c.mention.end += 1;
    }
    let split_proof = j::Evidence {
        pin: split_jp,
        closed: true,
        rows: &[left],
        facts: f::Evidence {
            pin: split_fp,
            contacts: &separated,
            ..facts
        },
    };
    let got = j::verify(split_jp, split, selection, ext, item, split_proof).unwrap();
    assert_eq!(got.coverage, [Covered(1), Split]);
    assert_eq!(got.facts.contacts, [2, 9]);
    assert_eq!(got.facts.pivot_mentions, [1, 2]);
    assert_eq!(
        j::verify(jp, split, selection, ext, item, split_proof),
        Err(j::Error::Approval)
    );
}
