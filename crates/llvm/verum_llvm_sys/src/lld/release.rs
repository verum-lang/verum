/// LLD puts the release immediately after its own marker, optionally
/// preceded by a vendor and followed by a revision or compatibility text.
pub fn parse(banner: &str) -> Option<&str> {
    let mut fields = banner.lines().next()?.split_ascii_whitespace();
    fields.find(|word| *word == "LLD")?;
    fields.next()
}
