# Verum brand assets

[The Verum emblem](verum-emblem.svg) is the master artwork. Its inner axes meet
at (50, 56.152) on the 100-unit grid. The light and the ribbon use the same
centerline. Keep the flat bevel aligned with the outline when editing the path.

| Use | Artwork |
| --- | --- |
| README, application artwork, social card and print | `verum-emblem.svg` |
| Navigation, Studio and small UI elements | `verum-compact.svg` |
| Browser tabs, 16–32 px | `verum-micro.svg` |
| Single-color artwork and file icons | `verum-mono.svg`, `verum-file-light.svg`, `verum-file-dark.svg` |

Run `node scripts/brand/export.mjs` from the repository root with librsvg
and cwebp installed. The exporter renders PNGs from the optical artwork up
to 128 px and the detailed emblem from 180 px. The ICO contains four sizes.
The PDF uses the vector master. Studio embeds the PNGs during its UI build.
