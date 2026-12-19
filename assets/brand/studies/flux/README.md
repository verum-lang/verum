# Verum · Flux

This is a design study. The site's, Studio's and the extension's production assets remain unchanged.

The centerline in `logo.svg`, `compact.svg` and `mono.svg` uses a 100-unit square. The left inner terminal ends at (50, 56.152), where the two inner axes meet. Both have a rise of 1.9 units per horizontal unit. The ribbon is 11.7 units wide in the detailed mark. Its round caps and the light share the same endpoints.

- `logo.svg` separates the flat titanium bevel (`rim`), surface gradient (`surface`) and inner light (`filament`). The bevel is fitted to the outline. Adjust its facets if the centerline changes.
- `compact.svg` is the small gradient mark for the website header and the extension listing. `mono.svg` is the single-color version.
- `micro.svg`, `file-light.svg` and `file-dark.svg` use the same optical drawing on a 16-unit grid. The terminal is centered at x = 8.

To export with Node.js and librsvg's `rsvg-convert`, use a separate output folder.

```sh
node assets/brand/studies/flux/export.mjs /tmp/verum-flux
```

The exporter copies the six SVGs, renders transparent PNGs and packs a four-size ICO. The 16 and 32 px entries use the micro drawing. The 48 and 256 px entries use the compact drawing.
