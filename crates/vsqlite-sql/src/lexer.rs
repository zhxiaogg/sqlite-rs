//! Total, panic-free SQLite3-dialect lexer.

use crate::SqlError;

/// Byte-offset span within the original SQL input string.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// A single lexical token with its source span.
#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Token kinds recognized by the SQLite3-dialect lexer.
#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    /// Unquoted identifier or keyword (stored as-is; matched case-insensitively).
    Ident(String),
    /// Quoted identifier (`"foo"`, `` `foo` ``, `[foo]`) — never treated as a keyword.
    QuotedIdent(String),
    /// Signed 64-bit integer literal (decimal or `0x` hex).
    Integer(i64),
    /// Floating-point numeric literal.
    Float(f64),
    /// Single-quoted string literal (`'...'` with `''` unescaped).
    String(String),
    /// Hex blob literal (`X'...'` or `x'...'`).
    Blob(Vec<u8>),
    /// Bound parameter: `?` (`None`), `?N` (`Some("N")`), or `:name`/`@name`/`$name`.
    Param(Option<String>),

    // Punctuation
    LParen,
    RParen,
    Comma,
    Semicolon,
    Dot,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Concat,  // ||
    Eq,      // = or ==
    Ne,      // != or <>
    Lt,      // <
    Le,      // <=
    Gt,      // >
    Ge,      // >=
    BitAnd,  // &
    BitOr,   // |
    BitNot,  // ~
    ShiftL,  // <<
    ShiftR,  // >>

    /// End of input sentinel.
    Eof,
}

/// Tokenizes a SQLite3-dialect SQL string into a vector of [`Token`]s ending with
/// [`TokenKind::Eof`]. Never panics on arbitrary UTF-8 input.
pub fn tokenize(input: &str) -> Result<Vec<Token>, SqlError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < len {
        let b = bytes[i];

        // Skip ASCII whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }

        // Line comment: -- ...
        if b == b'-' && i + 1 < len && bytes[i + 1] == b'-' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Block comment: /* ... */
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            let mut closed = false;
            while i + 1 < len {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(SqlError::Syntax("unterminated block comment".into()));
            }
            continue;
        }

        let start = i;

        // Blob literal: X'...' or x'...'
        if (b == b'x' || b == b'X') && i + 1 < len && bytes[i + 1] == b'\'' {
            i += 2;
            let hex_start = i;
            while i < len && bytes[i] != b'\'' {
                i += 1;
            }
            if i >= len {
                return Err(SqlError::Syntax("unterminated blob literal".into()));
            }
            let hex_slice = &input[hex_start..i];
            i += 1; // closing quote
            let blob = decode_hex_blob(hex_slice)?;
            tokens.push(Token {
                kind: TokenKind::Blob(blob),
                span: Span { start, end: i },
            });
            continue;
        }

        // Single-quoted string literal: '...'
        if b == b'\'' {
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < len {
                if bytes[i] == b'\'' {
                    if i + 1 < len && bytes[i + 1] == b'\'' {
                        s.push('\'');
                        i += 2;
                    } else {
                        i += 1;
                        closed = true;
                        break;
                    }
                } else {
                    let ch = next_char(input, i)?;
                    s.push(ch);
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err(SqlError::Syntax("unterminated string literal".into()));
            }
            tokens.push(Token {
                kind: TokenKind::String(s),
                span: Span { start, end: i },
            });
            continue;
        }

        // Double-quoted or backtick-quoted identifier
        if b == b'"' || b == b'`' {
            let quote = b;
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < len {
                if bytes[i] == quote {
                    if i + 1 < len && bytes[i + 1] == quote {
                        s.push(quote as char);
                        i += 2;
                    } else {
                        i += 1;
                        closed = true;
                        break;
                    }
                } else {
                    let ch = next_char(input, i)?;
                    s.push(ch);
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err(SqlError::Syntax("unterminated quoted identifier".into()));
            }
            tokens.push(Token {
                kind: TokenKind::QuotedIdent(s),
                span: Span { start, end: i },
            });
            continue;
        }

        // Bracket-quoted identifier: [ident]
        if b == b'[' {
            i += 1;
            let content_start = i;
            while i < len && bytes[i] != b']' {
                i += 1;
            }
            if i >= len {
                return Err(SqlError::Syntax("unterminated bracket identifier".into()));
            }
            let s = input[content_start..i].to_owned();
            i += 1;
            tokens.push(Token {
                kind: TokenKind::QuotedIdent(s),
                span: Span { start, end: i },
            });
            continue;
        }

        // Bound parameter: ? or ?NNN
        if b == b'?' {
            i += 1;
            let num_start = i;
            while i < len && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let param = if i > num_start {
                Some(input[num_start..i].to_owned())
            } else {
                None
            };
            tokens.push(Token {
                kind: TokenKind::Param(param),
                span: Span { start, end: i },
            });
            continue;
        }

        // Named parameter: :name, @name, $name
        if b == b':' || b == b'@' || b == b'$' {
            i += 1;
            let name_start = i;
            while i < len && is_ident_continue_byte(bytes[i]) {
                i += 1;
            }
            if i == name_start {
                return Err(SqlError::Syntax(format!(
                    "expected parameter name after '{}' at byte {start}",
                    b as char
                )));
            }
            tokens.push(Token {
                kind: TokenKind::Param(Some(input[start..i].to_owned())),
                span: Span { start, end: i },
            });
            continue;
        }

        // Numeric literal (decimal, hex 0x..., or float starting with digit or `.digit`)
        if b.is_ascii_digit() || (b == b'.' && i + 1 < len && bytes[i + 1].is_ascii_digit()) {
            let (kind, next_i) = scan_number(input, i)?;
            i = next_i;
            tokens.push(Token {
                kind,
                span: Span { start, end: i },
            });
            continue;
        }

        // Identifier / keyword (ASCII or non-ASCII UTF-8 letters/underscore)
        if is_ident_start_byte(b) || b >= 0x80 {
            while i < len {
                let cb = bytes[i];
                if is_ident_continue_byte(cb) {
                    i += 1;
                } else if cb >= 0x80 {
                    let ch = next_char(input, i)?;
                    if ch.is_alphanumeric() || ch == '_' {
                        i += ch.len_utf8();
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            if i == start {
                let ch = next_char(input, i)?;
                return Err(SqlError::Syntax(format!(
                    "unexpected character '{ch}' at byte {start}"
                )));
            }
            tokens.push(Token {
                kind: TokenKind::Ident(input[start..i].to_owned()),
                span: Span { start, end: i },
            });
            continue;
        }

        // Two-character operators
        if i + 1 < len {
            let two = (b, bytes[i + 1]);
            let kind = match two {
                (b'|', b'|') => Some(TokenKind::Concat),
                (b'=', b'=') => Some(TokenKind::Eq),
                (b'!', b'=') | (b'<', b'>') => Some(TokenKind::Ne),
                (b'<', b'=') => Some(TokenKind::Le),
                (b'>', b'=') => Some(TokenKind::Ge),
                (b'<', b'<') => Some(TokenKind::ShiftL),
                (b'>', b'>') => Some(TokenKind::ShiftR),
                _ => None,
            };
            if let Some(kind) = kind {
                i += 2;
                tokens.push(Token {
                    kind,
                    span: Span { start, end: i },
                });
                continue;
            }
        }

        // Single-character punctuation & operators
        let kind = match b {
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b',' => TokenKind::Comma,
            b';' => TokenKind::Semicolon,
            b'.' => TokenKind::Dot,
            b'+' => TokenKind::Plus,
            b'-' => TokenKind::Minus,
            b'*' => TokenKind::Star,
            b'/' => TokenKind::Slash,
            b'%' => TokenKind::Percent,
            b'=' => TokenKind::Eq,
            b'<' => TokenKind::Lt,
            b'>' => TokenKind::Gt,
            b'&' => TokenKind::BitAnd,
            b'|' => TokenKind::BitOr,
            b'~' => TokenKind::BitNot,
            _ => {
                return Err(SqlError::Syntax(format!(
                    "unexpected character '{}' at byte {start}",
                    b as char
                )));
            }
        };
        i += 1;
        tokens.push(Token {
            kind,
            span: Span { start, end: i },
        });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span {
            start: len,
            end: len,
        },
    });
    Ok(tokens)
}

#[inline]
fn is_ident_start_byte(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
fn is_ident_continue_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

fn next_char(input: &str, idx: usize) -> Result<char, SqlError> {
    input
        .get(idx..)
        .and_then(|s| s.chars().next())
        .ok_or_else(|| SqlError::Syntax("invalid UTF-8 boundary in SQL input".into()))
}

fn decode_hex_blob(hex: &str) -> Result<Vec<u8>, SqlError> {
    let bytes = hex.as_bytes();
    if !bytes.len().is_multiple_of(2) {
        return Err(SqlError::Syntax(
            "blob hex literal must have an even number of hex digits".into(),
        ));
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0usize;
    while i < bytes.len() {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, SqlError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(SqlError::Syntax(format!(
            "invalid hex digit '{}' in blob literal",
            b as char
        ))),
    }
}

fn scan_number(input: &str, start: usize) -> Result<(TokenKind, usize), SqlError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = start;

    // Hex integer literal: 0x... or 0X...
    if bytes[i] == b'0' && i + 1 < len && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
        i += 2;
        let hex_start = i;
        while i < len && bytes[i].is_ascii_hexdigit() {
            i += 1;
        }
        if i == hex_start {
            return Err(SqlError::Syntax("invalid hexadecimal literal".into()));
        }
        let hex_str = &input[hex_start..i];
        let val = u64::from_str_radix(hex_str, 16)
            .map_err(|_| SqlError::Syntax(format!("hex integer overflow: 0x{hex_str}")))?;
        return Ok((TokenKind::Integer(val as i64), i));
    }

    let mut is_float = false;
    while i < len && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i < len && bytes[i] == b'.' {
        is_float = true;
        i += 1;
        while i < len && bytes[i].is_ascii_digit() {
            i += 1;
        }
    }
    if i < len && (bytes[i] == b'e' || bytes[i] == b'E') {
        is_float = true;
        i += 1;
        if i < len && (bytes[i] == b'+' || bytes[i] == b'-') {
            i += 1;
        }
        let exp_start = i;
        while i < len && bytes[i].is_ascii_digit() {
            i += 1;
        }
        if i == exp_start {
            return Err(SqlError::Syntax("invalid exponent in numeric literal".into()));
        }
    }

    let slice = &input[start..i];
    if is_float {
        let f = slice
            .parse::<f64>()
            .map_err(|_| SqlError::Syntax(format!("invalid float literal: {slice}")))?;
        Ok((TokenKind::Float(f), i))
    } else if let Ok(v) = slice.parse::<i64>() {
        Ok((TokenKind::Integer(v), i))
    } else {
        // SQLite promotes overflowing integer literals to REAL.
        let f = slice
            .parse::<f64>()
            .map_err(|_| SqlError::Syntax(format!("invalid numeric literal: {slice}")))?;
        Ok((TokenKind::Float(f), i))
    }
}
