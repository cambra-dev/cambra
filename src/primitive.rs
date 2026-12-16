//! The scalar functions the compiler supplies as the bodies of pure `@Builtin def`s
//! (`docs/chl-spec.md`, "9.16 The std root"): what each one computes on one row's values, and the
//! types its implementation reads and answers.
//!
//! The `@Builtin def` declares a primitive's type, and lowering stamps that type on the
//! [`crate::ccl::Builtin::Primitive`] node. Lowering refuses a declaration whose types, under any
//! refinement, differ from the primitive's [`Signature`], so the runtime receives and answers
//! only the types the implementation handles. Constant evaluation calls the same row functions.
//! The runtime maps [`row`]'s function for a primitive over one column per parameter
//! (`crate::interpreter::primitive_op`). This module lives below `ccl` and the interpreter, as
//! [`crate::scalar_ops`] does, because the layering forbids `ccl` from depending on the
//! interpreter.

use crate::constant_eval::{ConstEvalError, MAX_FOLDED_BYTES, MAX_FOLDED_INT_BITS};
use crate::int::Int;

/// Each row names the compiler primitive, its CHL declaration, and its typed row function.
/// Both the column kernel and constant evaluator derive their dispatch from this inventory.
///
/// An integer parameter reads the exact value. The row function owns conversions to a
/// bounded domain.
macro_rules! primitives {
    ($consumer:ident) => {
        $consumer! {
            StringLen, "std::string", "len", len(s: String) -> Base(Int);
            StringFromInt, "std::string", "from_int", from_int(n: Int) -> Base(String);
            StringParseInt, "std::string", "parse_int", parse_int(s: String) -> Option(Int);
            StringToLower, "std::string", "to_lower", to_lower(s: String) -> Base(String);
            StringToUpper, "std::string", "to_upper", to_upper(s: String) -> Base(String);
            StringTrim, "std::string", "trim", trim(s: String) -> Base(String);
            StringContains, "std::string", "contains", contains(s: String, part: String) -> Base(Bool);
            StringStartsWith, "std::string", "starts_with", starts_with(s: String, prefix: String) -> Base(Bool);
            StringEndsWith, "std::string", "ends_with", ends_with(s: String, suffix: String) -> Base(Bool);
            StringSlice, "std::string", "slice", slice(s: String, start: Int, end: Int) -> Base(String);
            StringReplace, "std::string", "replace", replace(s: String, part: String, by: String) -> Base(String);
            StringCodePoint, "std::string", "code_point", code_point(s: String) -> Option(Int);
            StringFromCodePoint, "std::string", "from_code_point", from_code_point(n: Int) -> Option(String);
            StringTrimStart, "std::string", "trim_start", trim_start(s: String) -> Base(String);
            StringTrimEnd, "std::string", "trim_end", trim_end(s: String) -> Base(String);
            StringIsDigit, "std::string", "is_digit", is_digit(s: String) -> Base(Bool);
            StringIsAlpha, "std::string", "is_alpha", is_alpha(s: String) -> Base(Bool);
            StringIsSpace, "std::string", "is_space", is_space(s: String) -> Base(Bool);
            StringFind, "std::string", "find", find(s: String, part: String) -> Option(Int);
            StringCount, "std::string", "count", count(s: String, part: String) -> Base(Int);
            StringRepeat, "std::string", "repeat", repeat(s: String, n: Int) -> Base(String);
            StringRfind, "std::string", "rfind", rfind(s: String, part: String) -> Option(Int);
            StringIsUpper, "std::string", "is_upper", is_upper(s: String) -> Base(Bool);
            StringIsLower, "std::string", "is_lower", is_lower(s: String) -> Base(Bool);
            StringIsAlnum, "std::string", "is_alnum", is_alnum(s: String) -> Base(Bool);
            StringCasefold, "std::string", "casefold", casefold(s: String) -> Base(String);
            EncodingBase64Encode, "std::encoding", "base64_encode", base64_encode(s: String) -> Base(String);
            EncodingBase64Decode, "std::encoding", "base64_decode", base64_decode(s: String) -> Option(String);
            EncodingUrlEncode, "std::encoding", "url_encode", url_encode(s: String) -> Base(String);
            EncodingUrlDecode, "std::encoding", "url_decode", url_decode(s: String) -> Option(String);
            EncodingHtmlEscape, "std::encoding", "html_escape", html_escape(s: String) -> Base(String);
            EncodingJsonQuote, "std::encoding", "json_quote", json_quote(s: String) -> Base(String);
            HttpPath, "std::http", "path", path_owned(target: String) -> Base(String);
            HttpFormField, "std::http", "form_field", form_field(form: String, name: String) -> Option(String);
            HashSha256Hex, "std::hash", "sha256_hex", sha256_hex(s: String) -> Base(String);
            HashHmacKeyUtf8, "std::hash", "hmac_key_utf8", hmac_key_utf8(s: String) -> Base(String);
            HashHmacKeyFromBase64, "std::hash", "__hmac_key_from_base64", hmac_key_from_base64(s: String) -> Option(String);
            HashHmacSha256, "std::hash", "hmac_sha256", hmac_sha256(key: String, message: String) -> Base(String);
            HashHmacVerify, "std::hash", "hmac_verify", hmac_verify(key: String, message: String, tag: String) -> Base(Bool);
            HashHmacVerifyHex, "std::hash", "hmac_verify_hex", hmac_verify_hex(key: String, message: String, tag: String) -> Base(Bool);
            HashHmacVerifyBase64, "std::hash", "hmac_verify_base64", hmac_verify_base64(key: String, message: String, tag: String) -> Base(Bool);
            HashHmacTagToBase64, "std::hash", "hmac_tag_to_base64", hmac_tag_to_base64(tag: String) -> Base(String);
            HashSha256Int, "std::hash", "sha256_int", sha256_int(s: String) -> Base(Int);
            MathAbs, "std::math", "abs", abs(n: Int) -> Base(Int);
            MathMod, "std::math", "mod", modulo(a: Int, b: Int) -> Base(Int);
        }
    };
}
pub(crate) use primitives;

/// A base type a primitive's implementation reads or answers, one of the base types a column
/// holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ScalarType {
    Int,
    Bool,
    String,
}

/// The type a primitive's implementation answers: a base type, or std's `Option` of one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ResultType {
    Base(ScalarType),
    Option(ScalarType),
}

/// The base types a primitive's implementation reads, one per parameter in the order the
/// declaration writes them, and the type it answers. The declaration states the primitive's type,
/// and lowering checks it against this.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Signature {
    pub params: &'static [ScalarType],
    pub result: ResultType,
}

/// A base value passed to a primitive during constant evaluation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ScalarValue {
    Int(Int),
    Bool(bool),
    String(smol_str::SmolStr),
}

/// The value a primitive answers during constant evaluation.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ScalarResult {
    Base(ScalarValue),
    Option(Option<ScalarValue>),
}

macro_rules! read_value {
    (String, $arg:ident) => {{
        let ScalarValue::String(s) = $arg else {
            return Err(ConstEvalError::Undefined);
        };
        s.as_str()
    }};
    (Int, $arg:ident) => {{
        let ScalarValue::Int(n) = $arg else {
            return Err(ConstEvalError::Undefined);
        };
        n
    }};
    (Bool, $arg:ident) => {{
        let ScalarValue::Bool(b) = $arg else {
            return Err(ConstEvalError::Undefined);
        };
        *b
    }};
}

macro_rules! result_value {
    (Base, $ty:ident, $result:expr) => {
        ScalarResult::Base(ScalarValue::$ty($result.into()))
    };
    (Option, $ty:ident, $result:expr) => {
        ScalarResult::Option($result.map(|v| ScalarValue::$ty(v.into())))
    };
}

macro_rules! define_primitives {
    ($($variant:ident, $module:literal, $name:literal, $func:ident($($arg:ident: $ty:ident),*) -> $kind:ident($result:ident);)*) => {
        /// A pure function the compiler supplies to a std declaration.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub(crate) enum Primitive {
            $(#[doc = concat!($module, "::", $name)]
            $variant,)*
        }

        impl Primitive {
            /// Every primitive.
            pub(crate) const ALL: &'static [Self] = &[$(Self::$variant,)*];

            /// The module and name of the declaration.
            pub(crate) fn declared_at(self) -> (&'static str, &'static str) {
                match self { $(Self::$variant => ($module, $name),)* }
            }

            /// The types the implementation reads and answers.
            pub(crate) fn signature(self) -> Signature {
                match self {
                    $(Self::$variant => Signature {
                        params: &[$(ScalarType::$ty,)*],
                        result: ResultType::$kind(ScalarType::$result),
                    },)*
                }
            }

            /// Evaluate at link time within the compile-time result cap.
            pub(crate) fn evaluate(self, args: &[ScalarValue]) -> Result<ScalarResult, ConstEvalError> {
                self.check_constant_args(args)?;
                let result = match self {
                    $(Self::$variant => {
                        let [$($arg),*] = args else { return Err(ConstEvalError::Undefined) };
                        result_value!($kind, $result, row::$func($(read_value!($ty, $arg)),*))
                    },)*
                };
                let value = match &result {
                    ScalarResult::Base(value) => Some(value),
                    ScalarResult::Option(value) => value.as_ref(),
                };
                ConstEvalError::check_size(match value {
                    Some(ScalarValue::String(value)) => value.len() <= MAX_FOLDED_BYTES,
                    Some(ScalarValue::Int(value)) => value.bits() <= MAX_FOLDED_INT_BITS,
                    _ => true,
                })?;
                Ok(result)
            }
        }
    };
}
primitives!(define_primitives);

impl Primitive {
    /// The primitive supplied by a std declaration.
    pub(crate) fn supplied_by(module: &str, name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|p| p.declared_at() == (module, name))
    }

    /// The qualified spelling of a call.
    pub(crate) fn spelling(self) -> String {
        let (module, name) = self.declared_at();
        let last = module.rsplit("::").next().unwrap_or(module);
        format!("{last}::{name}")
    }

    /// Number of parameters.
    pub(crate) fn arity(self) -> usize {
        self.signature().params.len()
    }

    /// Bound result growth before allocating when the output size can exceed the input sizes
    /// by more than a constant factor.
    fn check_constant_args(self, args: &[ScalarValue]) -> Result<(), ConstEvalError> {
        use ScalarValue::{Int, String};
        match (self, args) {
            (Self::StringRepeat, [String(s), Int(n)]) => {
                let count = row::repeat_count(s, n).ok_or(ConstEvalError::Undefined)?;
                ConstEvalError::check_size(s.len() * count <= MAX_FOLDED_BYTES)
            }
            (Self::StringReplace, [String(s), String(part), String(by)]) => {
                let matches = s.matches(part.as_str()).count();
                let remaining = s.len() - matches * part.len();
                ConstEvalError::check_size(
                    remaining.saturating_add(matches.saturating_mul(by.len())) <= MAX_FOLDED_BYTES,
                )
            }
            (Self::MathMod, [Int(_), Int(b)]) if b.is_zero() => Err(ConstEvalError::Undefined),
            _ => Ok(()),
        }
    }
}

/// What each primitive computes on one row's values, one function per [`Primitive`].
pub(crate) mod row {
    use smol_str::{SmolStr, format_smolstr};

    use crate::int::Int;

    /// The number of characters in `s`, each a Unicode scalar value. A string's length never
    /// exceeds `isize::MAX` bytes, and each character takes at least one, so the count fits an
    /// `i64`.
    pub(crate) fn len(s: &str) -> i64 {
        i64::try_from(s.chars().count()).expect("a string holds at most isize::MAX characters")
    }

    /// `n` in decimal, with a leading `-` when it is negative.
    pub(crate) fn from_int(n: &Int) -> SmolStr {
        format_smolstr!("{n}")
    }

    /// The full Unicode lowercase mapping of `s`, including contextual mappings.
    pub(crate) fn to_lower(s: &str) -> SmolStr {
        SmolStr::from(s.to_lowercase())
    }

    /// `s` with each character mapped to its Unicode uppercase.
    pub(crate) fn to_upper(s: &str) -> SmolStr {
        SmolStr::from(s.to_uppercase())
    }

    /// `s` with each character replaced by its full Unicode case folding, as Python's
    /// `s.casefold()`: `"Straße"` folds to `"strasse"`. Folding is for comparing strings without
    /// case, not for display.
    pub(crate) fn casefold(s: &str) -> SmolStr {
        SmolStr::from(unicase::UniCase::unicode(s).to_folded_case())
    }

    /// `s` without the whitespace ([`is_whitespace`]) at either end.
    pub(crate) fn trim(s: &str) -> SmolStr {
        SmolStr::from(s.trim_matches(is_whitespace))
    }

    /// `s` without the whitespace ([`is_whitespace`]) at its start.
    pub(crate) fn trim_start(s: &str) -> SmolStr {
        SmolStr::from(s.trim_start_matches(is_whitespace))
    }

    /// `s` without the whitespace ([`is_whitespace`]) at its end.
    pub(crate) fn trim_end(s: &str) -> SmolStr {
        SmolStr::from(s.trim_end_matches(is_whitespace))
    }

    /// Whether `s` holds at least one character and each is an ASCII digit, `0` through `9`: the
    /// digits [`parse_int`] reads. Python's `str.isdigit` also accepts the digits of other
    /// scripts and superscripts, such as `٣` and `²`.
    pub(crate) fn is_digit(s: &str) -> bool {
        !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
    }

    /// Whether `s` holds at least one character and each has Unicode's `Alphabetic` property.
    /// Python's `str.isalpha` accepts letters only, Unicode's categories `Lu`, `Ll`, `Lt`, `Lm`
    /// and `Lo`, so it rejects the letter numbers, such as `Ⅻ`, and the marks, such as U+093E,
    /// that `Alphabetic` also holds.
    pub(crate) fn is_alpha(s: &str) -> bool {
        !s.is_empty() && s.chars().all(char::is_alphabetic)
    }

    /// Whether `s` holds at least one character and each is whitespace ([`is_whitespace`]), as
    /// Python's `str.isspace` answers.
    pub(crate) fn is_space(s: &str) -> bool {
        !s.is_empty() && s.chars().all(is_whitespace)
    }

    /// Whether `s` holds at least one character and each is a letter, as [`is_alpha`] reads one,
    /// or a digit, as [`is_digit`] reads one. Python's `str.isalnum` also accepts the digits of
    /// other scripts and numerals such as `½`.
    pub(crate) fn is_alnum(s: &str) -> bool {
        !s.is_empty() && s.chars().all(|c| c.is_alphabetic() || c.is_ascii_digit())
    }

    /// Whether `s` holds at least one uppercase character and no lowercase or titlecase one, as
    /// Python's `str.isupper` answers. Uppercase and lowercase are Unicode's `Uppercase` and
    /// `Lowercase` properties, and a character with neither and no titlecase, such as a digit, is
    /// ignored: `is_upper("ABC1")` holds.
    pub(crate) fn is_upper(s: &str) -> bool {
        cased_as(s, char::is_uppercase, char::is_lowercase)
    }

    /// Whether `s` holds at least one lowercase character and no uppercase or titlecase one, as
    /// Python's `str.islower` answers, reading cases as [`is_upper`] does.
    pub(crate) fn is_lower(s: &str) -> bool {
        cased_as(s, char::is_lowercase, char::is_uppercase)
    }

    /// Whether some character of `s` is `case` and none is `other` or titlecase.
    fn cased_as(s: &str, case: fn(char) -> bool, other: fn(char) -> bool) -> bool {
        let mut cased = false;
        for c in s.chars() {
            if other(c) || is_titlecase(c) {
                return false;
            }
            cased |= case(c);
        }
        cased
    }

    /// Whether `c` is a titlecase letter, Unicode's category `Lt`, such as `ǅ`: a capital
    /// followed by a small letter, written as one character. Unicode has held the same 31 since
    /// version 3.2, and Rust's `char` has no test for them.
    fn is_titlecase(c: char) -> bool {
        matches!(
            c,
            '\u{1c5}'
                | '\u{1c8}'
                | '\u{1cb}'
                | '\u{1f2}'
                | '\u{1f88}'..='\u{1f8f}'
                | '\u{1f98}'..='\u{1f9f}'
                | '\u{1fa8}'..='\u{1faf}'
                | '\u{1fbc}'
                | '\u{1fcc}'
                | '\u{1ffc}'
        )
    }

    /// Whether `part` occurs in `s`.
    pub(crate) fn contains(s: &str, part: &str) -> bool {
        s.contains(part)
    }

    /// The position, in characters, of the first occurrence of `part` in `s`, as Python's
    /// `s.find(part)` answers it; `None` where `part` does not occur. The empty string occurs at
    /// position `0`.
    pub(crate) fn find(s: &str, part: &str) -> Option<i64> {
        s.find(part).map(|byte| len(&s[..byte]))
    }

    /// The position, in characters, of the last occurrence of `part` in `s`, as Python's
    /// `s.rfind(part)` answers it; `None` where `part` does not occur. The empty string's last
    /// occurrence is at the end, position [`len`]`(s)`.
    pub(crate) fn rfind(s: &str, part: &str) -> Option<i64> {
        s.rfind(part).map(|byte| len(&s[..byte]))
    }

    /// The number of occurrences of `part` in `s`, found left to right without overlap, as
    /// [`replace`] finds them. The empty string occurs before each character and at the end, so
    /// it occurs one more time than `s` has characters. That count fits an `i64`, as [`len`]'s
    /// does.
    pub(crate) fn count(s: &str, part: &str) -> i64 {
        i64::try_from(s.matches(part).count()).expect("a string holds fewer than i64::MAX matches")
    }

    /// Whether `s` begins with `prefix`.
    pub(crate) fn starts_with(s: &str, prefix: &str) -> bool {
        s.starts_with(prefix)
    }

    /// Whether `s` ends with `suffix`.
    pub(crate) fn ends_with(s: &str, suffix: &str) -> bool {
        s.ends_with(suffix)
    }

    /// `s` with each occurrence of `part` replaced by `replacement`, the occurrences found left to
    /// right without overlap.
    pub(crate) fn replace(s: &str, part: &str, replacement: &str) -> SmolStr {
        SmolStr::from(s.replace(part, replacement))
    }

    /// `s` repeated `n` times, as Python's `s * n`: empty where `n` is `0` or negative.
    ///
    /// # Panics
    ///
    /// Where the result would take more than `isize::MAX` bytes, the most a string holds. A
    /// smaller result that memory cannot hold fails as any other allocation does.
    pub(crate) fn repeat(s: &str, n: &Int) -> SmolStr {
        let count = repeat_count(s, n).unwrap_or_else(|| {
            panic!(
                "`string::repeat` of {} bytes {n} times exceeds the largest string, isize::MAX bytes",
                s.len()
            )
        });
        SmolStr::from(s.repeat(count))
    }

    /// A repeat count checked against the length of its result.
    pub(super) fn repeat_count(s: &str, n: &Int) -> Option<usize> {
        if n.is_zero() || n.is_negative() || s.is_empty() {
            return Some(0);
        }
        let count = usize::try_from(n.to_u64()?).ok()?;
        (count <= isize::MAX as usize / s.len()).then_some(count)
    }

    /// The Unicode scalar value of `s`'s one character, as Python's `ord(s)` answers it; `None`
    /// where `s` holds no character or more than one.
    pub(crate) fn code_point(s: &str) -> Option<i64> {
        let mut chars = s.chars();
        match (chars.next(), chars.next()) {
            (Some(c), None) => Some(i64::from(u32::from(c))),
            _ => None,
        }
    }

    /// The string of one character whose scalar value is `n`, as Python's `chr(n)` answers it;
    /// `None` where `n` is no Unicode scalar value: negative, above U+10FFFF, or a surrogate,
    /// U+D800 through U+DFFF. Python's `chr` answers a surrogate too, but a string here holds
    /// scalar values only.
    pub(crate) fn from_code_point(n: &Int) -> Option<SmolStr> {
        let c = char::from_u32(u32::try_from(n.to_u64()?).ok()?)?;
        Some(SmolStr::new(c.encode_utf8(&mut [0; 4])))
    }

    /// Whether `c` is whitespace: a character with Unicode's `White_Space` property, or one of
    /// the controls U+001C through U+001F (the file, group, record and unit separators). These
    /// are the characters Python's `str.isspace` accepts.
    pub(crate) fn is_whitespace(c: char) -> bool {
        c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
    }

    /// The `Int` that `s` spells in base 10, read as Python's `int(s)` reads one from ASCII
    /// digits. Inside whitespace at either end, `s` is an optional sign followed by runs of ASCII
    /// digits, each two runs separated by a single `_`. `None` where `s` spells no `Int`.
    ///
    /// One difference from Python: `int` rejects U+001C through U+001F around the digits,
    /// although `str.isspace` accepts them. This skips every character [`is_whitespace`] accepts,
    /// as [`trim`] removes them.
    pub(crate) fn parse_int(s: &str) -> Option<Int> {
        let s = s.trim_matches(is_whitespace);
        let (sign, digits) = match s.strip_prefix('-') {
            Some(digits) => ("-", digits),
            None => ("", s.strip_prefix('+').unwrap_or(s)),
        };
        let runs_are_digits = digits
            .split('_')
            .all(|run| !run.is_empty() && run.bytes().all(|b| b.is_ascii_digit()));
        if !runs_are_digits {
            return None;
        }
        format!("{sign}{}", digits.replace('_', "")).parse().ok()
    }

    /// The characters of `s` at positions `start` up to and excluding `end`, as Python's
    /// `s[start:end]` takes them. A negative position counts back from the end, so `-1` is the
    /// last character. Each position is then clamped to `0` through the number of characters,
    /// and the result is empty where `end` is at or before `start`.
    pub(crate) fn slice(s: &str, start: &Int, end: &Int) -> SmolStr {
        let len = len(s);
        // A negative `position` plus a non-negative `len` cannot overflow.
        let index = |position: i64| {
            let from_start = if position < 0 {
                position + len
            } else {
                position
            };
            usize::try_from(from_start.clamp(0, len)).expect("a clamped position is non-negative")
        };
        let (start, end) = (index(start.saturating_i64()), index(end.saturating_i64()));
        if end <= start {
            return SmolStr::default();
        }
        s.chars().skip(start).take(end - start).collect()
    }

    /// The base64 encoding of `s`'s UTF-8 bytes, with the standard alphabet and `=` padding
    /// (RFC 4648, section 4), as Python's `base64.b64encode(s.encode())` answers it.
    pub(crate) fn base64_encode(s: &str) -> SmolStr {
        use base64::Engine as _;
        SmolStr::from(base64::engine::general_purpose::STANDARD.encode(s))
    }

    /// The string whose UTF-8 bytes `s` encodes in base64, read as [`base64_encode`] writes it;
    /// `None` where `s` is not that encoding of any bytes, or the bytes are not UTF-8. So each
    /// string has exactly one encoding this reads: padding must be present, and the bits after
    /// the last byte must be zero. Python's `base64.b64decode(s, validate=True)` also accepts
    /// nonzero bits there, and without `validate=True` it also skips characters outside the
    /// alphabet, such as line breaks, and each `=` that is not the final padding.
    pub(crate) fn base64_decode(s: &str) -> Option<SmolStr> {
        use base64::Engine as _;
        let bytes = base64::engine::general_purpose::STANDARD.decode(s).ok()?;
        String::from_utf8(bytes).ok().map(SmolStr::from)
    }

    /// The bytes [`url_encode`] leaves as they are: RFC 3986's unreserved characters, the ASCII
    /// letters and digits and `-`, `.`, `_` and `~`.
    const URL_UNRESERVED: &percent_encoding::AsciiSet = &percent_encoding::NON_ALPHANUMERIC
        .remove(b'-')
        .remove(b'.')
        .remove(b'_')
        .remove(b'~');

    /// `s` with each UTF-8 byte outside RFC 3986's unreserved characters written as `%` and two
    /// uppercase hexadecimal digits, as Python's `urllib.parse.quote(s, safe="")` answers it. The
    /// result is one URL component: `/`, `?`, `&`, `=` and `+` are encoded too.
    pub(crate) fn url_encode(s: &str) -> SmolStr {
        SmolStr::from(percent_encoding::utf8_percent_encode(s, URL_UNRESERVED).to_string())
    }

    /// `s` with each `%` and two hexadecimal digits replaced by the byte they write; `None`
    /// where the resulting bytes are not UTF-8. A `%` that two hexadecimal digits do not follow
    /// stays as it is, and so does `+`, as in Python's `urllib.parse.unquote(s, errors="strict")`.
    /// Python's default `unquote(s)` replaces bytes that are not UTF-8 with U+FFFD instead.
    pub(crate) fn url_decode(s: &str) -> Option<SmolStr> {
        let decoded = percent_encoding::percent_decode_str(s).decode_utf8().ok()?;
        Some(SmolStr::from(decoded.as_ref()))
    }

    /// `s` with `&`, `<`, `>`, `"` and `'` replaced by their HTML character references, as
    /// Python's `html.escape(s)` answers it: `&amp;`, `&lt;`, `&gt;`, `&quot;` and `&#x27;`. The
    /// result stands for `s` in the text of any element except `script` and `style`, and in a
    /// quoted attribute value that holds text, such as `title` or `alt`.
    pub(crate) fn html_escape(s: &str) -> SmolStr {
        let mut escaped = String::with_capacity(s.len());
        for c in s.chars() {
            match c {
                '&' => escaped.push_str("&amp;"),
                '<' => escaped.push_str("&lt;"),
                '>' => escaped.push_str("&gt;"),
                '"' => escaped.push_str("&quot;"),
                '\'' => escaped.push_str("&#x27;"),
                c => escaped.push(c),
            }
        }
        SmolStr::from(escaped)
    }

    /// `s` as a JSON string literal (RFC 8259, section 7), quotes included, as Python's
    /// `json.dumps(s, ensure_ascii=False)` answers it. `"` and `\` are escaped with `\`, the
    /// controls U+0000 through U+001F as `\b`, `\f`, `\n`, `\r`, `\t` or `\u00` and two
    /// lowercase hexadecimal digits, and every other character stands as itself.
    pub(crate) fn json_quote(s: &str) -> SmolStr {
        SmolStr::from(serde_json::to_string(s).expect("a string serializes as JSON"))
    }

    /// The path of the request target `target`, the path before the HTTP server normalizes it to
    /// find a route (`crate::interpreter::http_server`): the part before the first
    /// `?`. Of an absolute-form target, `scheme://authority/path` (RFC 9112, section 3.2.2), it is
    /// the part from the first `/` after the authority, or `/` where there is none. Percent-encodings
    /// stay as they are. Python's `urllib.parse.urlsplit(target).path` also takes `#` to begin a
    /// fragment, which no request target holds, and reads a target beginning with `//` as an
    /// authority, where a request target's path may begin with an empty segment.
    pub(crate) fn path(target: &str) -> &str {
        let before_query = target.split('?').next().unwrap_or_default();
        match before_query.split_once("://") {
            Some((scheme, rest)) if !scheme.contains('/') => {
                rest.find('/').map_or("/", |slash| &rest[slash..])
            }
            _ => before_query,
        }
    }

    /// The value of the first field of `form` whose name is `name`, as Python's
    /// `urllib.parse.parse_qsl(form, keep_blank_values=True)` lists the fields; `None` where no
    /// field's name is `name`, or that field's value is not UTF-8. `form` is
    /// `application/x-www-form-urlencoded`: fields separated by `&`, each a name, then `=` and a
    /// value, with each `+` standing for a space. An empty field is skipped, and a field with no
    /// `=` has the empty value. Names and values are decoded as [`url_decode`] decodes after the
    /// `+`s are read, so a name that is not UTF-8 names no field. Python's `parse_qsl` replaces
    /// bytes that are not UTF-8 with U+FFFD instead.
    pub(crate) fn form_field(form: &str, name: &str) -> Option<SmolStr> {
        let decode = |part: &str| url_decode(&part.replace('+', " "));
        let (_, value) = form
            .split('&')
            .filter(|field| !field.is_empty())
            .map(|field| field.split_once('=').unwrap_or((field, "")))
            .find(|(field_name, _)| decode(field_name).as_deref() == Some(name))?;
        decode(value)
    }

    /// The request path as a string value.
    pub(crate) fn path_owned(target: &str) -> SmolStr {
        SmolStr::from(path(target))
    }

    /// The SHA-256 digest of `s`'s UTF-8 bytes (FIPS 180-4) in lowercase hexadecimal, as Python's
    /// `hashlib.sha256(s.encode()).hexdigest()` answers it.
    pub(crate) fn sha256_hex(s: &str) -> SmolStr {
        use sha2::Digest as _;
        lower_hex(&sha2::Sha256::digest(s.as_bytes()))
    }

    /// The bytes of the hexadecimal text `s`, two digits of either case per byte; `None` where
    /// `s` holds anything else.
    fn hex_bytes(s: &str) -> Option<Vec<u8>> {
        let digits = s.as_bytes();
        if !digits.len().is_multiple_of(2) {
            return None;
        }
        let value = |d: u8| char::from(d).to_digit(16).map(|v| v as u8);
        digits
            .chunks(2)
            .map(|pair| Some(value(pair[0])? << 4 | value(pair[1])?))
            .collect()
    }

    /// The HMAC key of `s`'s UTF-8 bytes, as the lowercase hexadecimal of the key's bytes, which
    /// is how an `std::hash::HmacKey` holds a key: the bytes of a key need not be UTF-8.
    pub(crate) fn hmac_key_utf8(s: &str) -> SmolStr {
        lower_hex(s.as_bytes())
    }

    /// The HMAC key whose bytes `s` encodes in base64 (as [`base64_encode`] writes it, so
    /// `base64_decode`'s strictness applies), as the lowercase hexadecimal of those bytes; `None`
    /// where `s` is not such an encoding. Unlike [`base64_decode`], the bytes need not be UTF-8.
    pub(crate) fn hmac_key_from_base64(s: &str) -> Option<SmolStr> {
        use base64::Engine as _;
        let bytes = base64::engine::general_purpose::STANDARD.decode(s).ok()?;
        Some(lower_hex(&bytes))
    }

    /// The HMAC-SHA-256 (RFC 2104) of `message`'s UTF-8 bytes under the key whose bytes `key`
    /// holds in hexadecimal ([`hmac_key_utf8`]), as the lowercase hexadecimal of the 32-byte
    /// tag. Python's `hmac.new(key_bytes, message.encode(), hashlib.sha256).hexdigest()`
    /// answers it.
    ///
    /// An `std::hash::HmacKey` holds only hexadecimal text, so a key that is not hexadecimal
    /// is unreachable from a program; it reads as the empty key.
    pub(crate) fn hmac_sha256(key: &str, message: &str) -> SmolStr {
        lower_hex(&hmac_tag(key, message).into_bytes())
    }

    fn hmac_tag(key: &str, message: &str) -> hmac::digest::CtOutput<hmac::Hmac<sha2::Sha256>> {
        use hmac::{KeyInit as _, Mac as _};
        let key = hex_bytes(key).unwrap_or_default();
        let mut mac = hmac::Hmac::<sha2::Sha256>::new_from_slice(&key)
            .expect("HMAC takes a key of any length");
        mac.update(message.as_bytes());
        mac.finalize()
    }

    /// Whether the 32 bytes `tag` are the HMAC-SHA-256 of `message` under `key`
    /// ([`hmac_sha256`]). The comparison takes the same time wherever the two differ
    /// (`hmac`'s `CtOutput`).
    fn verifies(key: &str, message: &str, tag: &[u8]) -> bool {
        let Ok(tag) = <[u8; 32]>::try_from(tag) else {
            return false;
        };
        hmac_tag(key, message) == hmac::digest::CtOutput::new(tag.into())
    }

    /// Whether `tag`, the lowercase hexadecimal of 32 bytes an `std::hash::HmacSha256` holds, is
    /// the HMAC-SHA-256 of `message` under `key` ([`hmac_sha256`]). A `tag` that is not
    /// hexadecimal is unreachable from a program, and verifies nothing.
    pub(crate) fn hmac_verify(key: &str, message: &str, tag: &str) -> bool {
        hex_bytes(tag).is_some_and(|tag| verifies(key, message, &tag))
    }

    /// Whether `tag`, a received tag written as 64 hexadecimal digits of either case, is the
    /// HMAC-SHA-256 of `message` under `key`; `false` for any other text.
    pub(crate) fn hmac_verify_hex(key: &str, message: &str, tag: &str) -> bool {
        hex_bytes(tag).is_some_and(|tag| verifies(key, message, &tag))
    }

    /// Whether `tag`, a received tag written as the base64 of its 32 bytes (as
    /// [`base64_encode`] writes it), is the HMAC-SHA-256 of `message` under `key`; `false` for
    /// any other text.
    pub(crate) fn hmac_verify_base64(key: &str, message: &str, tag: &str) -> bool {
        use base64::Engine as _;
        base64::engine::general_purpose::STANDARD
            .decode(tag)
            .is_ok_and(|tag| verifies(key, message, &tag))
    }

    /// The base64 encoding (standard alphabet, with padding) of the 32 bytes the lowercase
    /// hexadecimal `tag` holds, which is how Standard Webhooks and RFC 9421 carry a MAC.
    ///
    /// An `std::hash::HmacSha256` holds only hexadecimal text, so a `tag` that is not
    /// hexadecimal is unreachable from a program; it reads as no bytes.
    pub(crate) fn hmac_tag_to_base64(tag: &str) -> SmolStr {
        use base64::Engine as _;
        let bytes = hex_bytes(tag).unwrap_or_default();
        SmolStr::from(base64::engine::general_purpose::STANDARD.encode(bytes))
    }

    /// The SHA-256 digest of `s`'s UTF-8 bytes, read as one big-endian unsigned integer, so the
    /// result is from `0` through `2**256 - 1`. In Python,
    /// `int.from_bytes(hashlib.sha256(s.encode()).digest(), "big")`. The value is fixed by the
    /// algorithm, so it never changes between runs, builds or versions.
    pub(crate) fn sha256_int(s: &str) -> Int {
        use sha2::Digest as _;
        Int::from_unsigned_be_bytes(&sha2::Sha256::digest(s.as_bytes()))
    }

    /// `bytes` in lowercase hexadecimal, two digits per byte.
    fn lower_hex(bytes: &[u8]) -> SmolStr {
        use std::fmt::Write as _;
        let mut hex = String::with_capacity(bytes.len() * 2);
        for byte in bytes {
            write!(hex, "{byte:02x}").expect("writing to a String succeeds");
        }
        SmolStr::from(hex)
    }

    /// The absolute value, defined for every `Int`.
    pub(crate) fn abs(n: &Int) -> Int {
        n.abs()
    }

    /// The remainder of floor division, which takes the divisor's sign ([`Int::floor_mod`]).
    pub(crate) fn modulo(a: &Int, b: &Int) -> Int {
        a.floor_mod(b)
    }
}

#[cfg(test)]
mod tests {
    use super::row::*;
    use super::*;

    /// Each primitive is found at the path it states, and no two state one path.
    #[test]
    fn a_primitive_is_found_by_its_declaration() {
        for &p in Primitive::ALL {
            let (module, name) = p.declared_at();
            assert_eq!(Primitive::supplied_by(module, name), Some(p));
        }
        assert_eq!(Primitive::supplied_by("std::string", "split"), None);
        assert_eq!(Primitive::StringLen.spelling(), "string::len");
    }

    /// `len` counts characters, not bytes.
    #[test]
    fn a_length_counts_characters() {
        for (s, n) in [("", 0), ("abc", 3), ("héllo", 5), ("日本", 2)] {
            assert_eq!(len(s), n);
        }
    }

    /// An `Int` is an optional sign and ASCII digits, a single `_` allowed between two digits,
    /// inside whitespace at either end. `Int` is unbounded, so no run of digits is too long.
    #[test]
    fn an_int_is_an_optional_sign_and_digits() {
        for (s, value) in [
            ("0", 0),
            ("42", 42),
            ("-7", -7),
            ("+7", 7),
            ("007", 7),
            (" 1", 1),
            ("1 ", 1),
            ("\t-12\n", -12),
            ("\u{3000}3", 3),
            ("\u{1c}5\u{1f}", 5),
            ("1_000", 1000),
            ("0_7", 7),
            ("+1_0", 10),
            ("9223372036854775807", i64::MAX),
            ("-9223372036854775808", i64::MIN),
        ] {
            assert_eq!(parse_int(s), Some(Int::from(value)), "{s:?}");
        }
        let ten = Int::from(10);
        for (s, value) in [
            ("9223372036854775808", Int::from(i64::MAX) + Int::ONE),
            ("-9223372036854775809", Int::from(i64::MIN) - Int::ONE),
            ("1_000000000000000000000000000000", ten.pow(&Int::from(30))),
            ("-1000000000000000000000000000000", -ten.pow(&Int::from(30))),
        ] {
            assert_eq!(parse_int(s), Some(value), "{s:?}");
        }
        for s in [
            "",
            "-",
            "+",
            " ",
            "- 1",
            "1 2",
            "+-1",
            "1__000",
            "_1",
            "1_",
            "-_1",
            "1.0",
            "0x10",
            "١٢",
            "9_223_372_036_854_775_808_",
        ] {
            assert_eq!(parse_int(s), None, "{s:?}");
        }
    }

    /// `from_int` writes what `parse_int` reads back.
    #[test]
    fn a_decimal_reads_back() {
        let beyond = Int::from(i64::MAX) * Int::from(i64::MAX);
        for n in [0, 1, -1, 1234, i64::MIN, i64::MAX].map(Int::from) {
            assert_eq!(parse_int(&from_int(&n)), Some(n));
        }
        for n in [beyond.clone(), -beyond] {
            assert_eq!(parse_int(&from_int(&n)), Some(n));
        }
        assert_eq!(from_int(&Int::from(-30)), "-30");
    }

    /// Case maps each character, so a mapping may change the length; `trim` removes whitespace at
    /// both ends only, the controls U+001C through U+001F included.
    #[test]
    fn case_and_whitespace_follow_unicode() {
        assert_eq!(to_lower("ÀbC"), "àbc");
        assert_eq!(to_upper("straße"), "STRASSE");
        assert_eq!(trim("\u{3000} a b \n"), "a b");
        assert_eq!(trim("\u{1c}a\u{1f}"), "a");
    }

    /// The empty string occurs in every string, at both ends.
    #[test]
    fn the_empty_string_occurs_everywhere() {
        assert!(contains("abc", ""));
        assert!(starts_with("abc", ""));
        assert!(ends_with("", ""));
        assert!(contains("abc", "bc"));
        assert!(!starts_with("abc", "bc"));
        assert!(ends_with("abc", "bc"));
        assert!(!contains("ab", "abc"));
    }

    /// A slice counts characters, counts a negative position back from the end, and clamps both
    /// positions into the string, as Python's `s[start:end]` does.
    #[test]
    fn a_slice_takes_positions_as_python_does() {
        assert_eq!(slice("héllo", &Int::from(1), &Int::from(3)), "él");
        assert_eq!(slice("héllo", &Int::from(-2), &Int::from(5)), "lo");
        assert_eq!(slice("héllo", &Int::from(1), &Int::from(-1)), "éll");
        assert_eq!(slice("héllo", &Int::from(-4), &Int::from(-2)), "él");
        assert_eq!(slice("héllo", &Int::from(-1), &Int::from(0)), "");
        assert_eq!(slice("héllo", &Int::from(-99), &Int::from(2)), "hé");
        assert_eq!(slice("héllo", &Int::from(3), &Int::from(99)), "lo");
        assert_eq!(slice("héllo", &Int::from(3), &Int::from(3)), "");
        assert_eq!(slice("héllo", &Int::from(4), &Int::from(1)), "");
        assert_eq!(
            slice("héllo", &Int::from(i64::MIN), &Int::from(i64::MAX)),
            "héllo"
        );
        assert_eq!(slice("", &Int::from(-1), &Int::from(1)), "");
    }

    /// Occurrences are replaced left to right without overlap; the empty string occurs between
    /// every two characters and at both ends.
    #[test]
    fn a_replacement_covers_each_occurrence() {
        assert_eq!(replace("a-b-c", "-", "+"), "a+b+c");
        assert_eq!(replace("aaa", "aa", "b"), "ba");
        assert_eq!(replace("ab", "", "-"), "-a-b-");
        assert_eq!(replace("ab", "x", "y"), "ab");
    }

    /// `trim_start` and `trim_end` each remove the whitespace `trim` removes, at one end.
    #[test]
    fn one_end_is_trimmed() {
        assert_eq!(trim_start("\u{1c} a b \n"), "a b \n");
        assert_eq!(trim_end("\u{1c} a b \u{3000}"), "\u{1c} a b");
        assert_eq!(trim_start("  "), "");
    }

    /// A class holds a string when it holds each of at least one character.
    #[test]
    fn a_class_holds_each_character() {
        assert!(is_digit("0123"));
        assert!(!is_digit(""));
        assert!(!is_digit("-1"));
        assert!(!is_digit("٣"));
        assert!(!is_digit("²"));
        assert!(is_alpha("héllo"));
        assert!(is_alpha("日本"));
        assert!(is_alpha("Ⅻ"));
        assert!(is_alpha("\u{93e}"));
        assert!(!is_alpha("a1"));
        assert!(!is_alpha(""));
        assert!(is_space(" \t\n\u{3000}\u{1f}"));
        assert!(!is_space(""));
        assert!(!is_space(" a"));
    }

    /// `rfind` answers the last occurrence's position in characters.
    #[test]
    fn the_last_occurrence_is_found() {
        assert_eq!(rfind("héllo", "l"), Some(3));
        assert_eq!(rfind("héllo", "x"), None);
        assert_eq!(rfind("abc", ""), Some(3));
        assert_eq!(rfind("aaa", "aa"), Some(1));
    }

    /// A case test reads the cased characters only, and a titlecase one fails both.
    #[test]
    fn a_case_test_reads_the_cased_characters() {
        assert!(is_upper("ABC1"));
        assert!(is_upper("ÀÉ"));
        assert!(!is_upper("123"));
        assert!(!is_upper("AbC"));
        assert!(!is_upper("A\u{1c5}B"));
        assert!(is_lower("abc1"));
        assert!(is_lower("straße"));
        assert!(!is_lower(""));
        assert!(!is_lower("a\u{1c5}"));
        assert!(!is_upper("\u{1c5}") && !is_lower("\u{1c5}"));
        assert!(is_alnum("abc123"));
        assert!(is_alnum("日本1"));
        assert!(!is_alnum("a-1"));
        assert!(!is_alnum("٣"));
        assert!(!is_alnum(""));
    }

    /// Folding maps case away fully, so strings differing in case compare equal once folded.
    #[test]
    fn folding_removes_case() {
        assert_eq!(casefold("Straße"), "strasse");
        assert_eq!(casefold("ﬁ"), "fi");
        assert_eq!(casefold("ΣΑΣ"), "σασ");
        assert_eq!(casefold("MiXeD"), "mixed");
        assert_eq!(casefold("STRASSE"), casefold("straße"));
    }

    /// `find` answers the first occurrence's position in characters, and `count` the occurrences
    /// `replace` replaces.
    #[test]
    fn occurrences_are_found_left_to_right() {
        assert_eq!(find("héllo", "l"), Some(2));
        assert_eq!(find("héllo", "x"), None);
        assert_eq!(find("abc", ""), Some(0));
        assert_eq!(find("", ""), Some(0));
        assert_eq!(count("aaaa", "aa"), 2);
        assert_eq!(count("a-b-c", "-"), 2);
        assert_eq!(count("ab", "x"), 0);
        assert_eq!(count("héllo", ""), 6);
        assert_eq!(count("", ""), 1);
    }

    /// A string repeats `n` times, and not at all for `n` at or below `0`.
    #[test]
    fn a_string_repeats() {
        assert_eq!(repeat("ab", &Int::from(3)), "ababab");
        assert_eq!(repeat("ab", &Int::from(0)), "");
        assert_eq!(repeat("ab", &Int::from(-2)), "");
        assert_eq!(repeat("", &Int::from(i64::MAX)), "");
    }

    /// A result longer than any string refuses rather than wrapping its length.
    #[test]
    #[should_panic(expected = "exceeds the largest string")]
    fn a_repetition_longer_than_any_string_refuses() {
        repeat("ab", &Int::from(i64::MAX));
    }

    /// `code_point` reads one character's scalar value, and `from_code_point` writes it back.
    #[test]
    fn a_code_point_reads_back() {
        assert_eq!(code_point("A"), Some(65));
        assert_eq!(code_point("é"), Some(0xe9));
        assert_eq!(code_point("😀"), Some(0x1f600));
        assert_eq!(code_point(""), None);
        assert_eq!(code_point("ab"), None);
        for n in [0, 65, 0xe9, 0xd7ff, 0xe000, 0x1f600, 0x10ffff] {
            let s = from_code_point(&Int::from(n)).expect("a scalar value");
            assert_eq!(code_point(&s), Some(n));
        }
        for n in [-1, 0xd800, 0xdfff, 0x110000, i64::MAX] {
            assert_eq!(from_code_point(&Int::from(n)), None, "{n:#x}");
        }
    }

    /// Each string has one encoding that decodes, the one `base64_encode` writes.
    #[test]
    fn base64_reads_back_only_its_own_encoding() {
        assert_eq!(base64_encode(""), "");
        assert_eq!(base64_encode("hi"), "aGk=");
        assert_eq!(base64_encode("héllo"), "aMOpbGxv");
        assert_eq!(base64_encode("🙂"), "8J+Zgg==");
        assert_eq!(base64_decode("aGk=").as_deref(), Some("hi"));
        assert_eq!(base64_decode("").as_deref(), Some(""));
        // Missing or excess padding, a line break, nonzero bits after the last byte, a length
        // no bytes have.
        for t in ["aGk", "aGk==", "aG\nk=", "aGl=", "a", "===="] {
            assert_eq!(base64_decode(t), None, "{t:?}");
        }
        // The byte 0xff, which is not UTF-8.
        assert_eq!(base64_decode("/w=="), None);
    }

    #[test]
    fn a_url_component_keeps_only_the_unreserved_characters() {
        assert_eq!(url_encode("a b/c"), "a%20b%2Fc");
        assert_eq!(url_encode("a+b=c&d?"), "a%2Bb%3Dc%26d%3F");
        assert_eq!(url_encode("~-._"), "~-._");
        assert_eq!(url_encode("é"), "%C3%A9");
        assert_eq!(url_decode("%C3%a9").as_deref(), Some("é"));
        assert_eq!(url_decode("a+b").as_deref(), Some("a+b"));
        for t in ["100%", "%zz", "%4", "%"] {
            assert_eq!(url_decode(t).as_deref(), Some(t), "{t:?}");
        }
        // A lone 0xe9 byte, which is not UTF-8.
        assert_eq!(url_decode("%e9"), None);
    }

    #[test]
    fn markup_and_json_escape_as_python_does() {
        assert_eq!(
            html_escape(r#"<a href="x">'&'</a>"#),
            "&lt;a href=&quot;x&quot;&gt;&#x27;&amp;&#x27;&lt;/a&gt;"
        );
        assert_eq!(json_quote(r#"a"b\c"#), r#""a\"b\\c""#);
        assert_eq!(json_quote("\n\t\r\u{8}\u{c}"), r#""\n\t\r\b\f""#);
        assert_eq!(
            json_quote("\u{0}\u{1f}\u{7f}é🙂"),
            "\"\\u0000\\u001f\u{7f}é🙂\""
        );
    }

    #[test]
    fn a_target_path_drops_the_query_and_an_absolute_form_authority() {
        assert_eq!(path("/items?id=7"), "/items");
        assert_eq!(path("/a%20b"), "/a%20b");
        assert_eq!(path("/p?a?b"), "/p");
        assert_eq!(path("//host/p?q=1"), "//host/p");
        assert_eq!(path("http://example.com/greet?x=1"), "/greet");
        assert_eq!(path("http://example.com"), "/");
        assert_eq!(path("http://example.com?x"), "/");
    }

    #[test]
    fn a_form_field_is_the_first_of_its_name() {
        let field = |form, name| form_field(form, name).map(|v| v.to_string());
        assert_eq!(field("a=1&b=2&a=3", "a").as_deref(), Some("1"));
        assert_eq!(field("a=1&b=2", "c"), None);
        // A field without `=` has the empty value, and empty fields are skipped.
        assert_eq!(field("&&flag&", "flag").as_deref(), Some(""));
        assert_eq!(field("=x", "").as_deref(), Some("x"));
        // `+` is a space and `%2B` a plus, in names and values; the first `=` splits.
        assert_eq!(field("a+b=c+d", "a b").as_deref(), Some("c d"));
        assert_eq!(field("a%2Bb=1%2B1=2", "a+b").as_deref(), Some("1+1=2"));
        assert_eq!(field("x=%zz", "x").as_deref(), Some("%zz"));
        // A lone 0xe9 byte, which is not UTF-8.
        assert_eq!(field("x=%e9", "x"), None);
    }

    #[test]
    fn digests_match_the_published_values() {
        assert_eq!(
            sha256_hex(""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex("abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        // RFC 4231, test case 2.
        let jefe = hmac_key_utf8("Jefe");
        assert_eq!(
            hmac_sha256(&jefe, "what do ya want for nothing?"),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
        );
        // A key longer than SHA-256's 64-byte block is hashed first.
        assert_eq!(
            hmac_sha256(&hmac_key_utf8(&"k".repeat(100)), "é"),
            "3ac1b3a5dd3261f739971f9de6cb1453d13028b88d2a08bb1e7c0cd12a28f365"
        );
    }

    /// A tag verifies under the key and message that made it and under no other.
    #[test]
    fn a_tag_verifies_only_under_its_key_and_message() {
        let jefe = hmac_key_utf8("Jefe");
        let tag = hmac_sha256(&jefe, "what do ya want for nothing?");
        assert!(hmac_verify(&jefe, "what do ya want for nothing?", &tag));
        assert!(!hmac_verify(&jefe, "what do ya want for nothing", &tag));
        assert!(!hmac_verify(
            &hmac_key_utf8("Jeff"),
            "what do ya want for nothing?",
            &tag
        ));
        let other = hmac_sha256(&jefe, "x");
        assert!(!hmac_verify(&jefe, "what do ya want for nothing?", &other));
        // A tag of another length has no message.
        assert!(!hmac_verify(&jefe, "x", "00"));
    }

    /// A received tag verifies in either encoding, and a tag of the wrong length or text does not.
    #[test]
    fn a_received_tag_verifies_in_its_encoding() {
        let jefe = hmac_key_utf8("Jefe");
        let m = "what do ya want for nothing?";
        let hex = "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";
        let base64 = hmac_tag_to_base64(hex);
        assert_eq!(base64, "W9zBRr9gdU5qBCQmCJV1x1oAPwidJzmDnexYuWTsOEM=");
        assert!(hmac_verify_hex(&jefe, m, hex));
        assert!(hmac_verify_hex(&jefe, m, &hex.to_uppercase()));
        assert!(hmac_verify_base64(&jefe, m, &base64));
        // The hexadecimal of the base64 text is not the tag.
        assert!(!hmac_verify_base64(&jefe, m, hex));
        assert!(!hmac_verify_hex(&jefe, m, &base64));
        assert!(!hmac_verify_hex(&jefe, m, &hex[2..]));
        assert!(!hmac_verify_hex(&jefe, m, "zz"));
        assert!(!hmac_verify_base64(&jefe, m, "aGk="));
        assert!(!hmac_verify_hex(&hmac_key_utf8("Jeff"), m, hex));
        // A key's bytes need not be UTF-8.
        assert_eq!(hmac_key_from_base64("/w==").as_deref(), Some("ff"));
        assert_eq!(hmac_key_from_base64("/w"), None);
    }

    /// The values Python computes from the same digests, so they never change.
    #[test]
    fn an_int_hash_is_fixed_by_the_digest() {
        let int = |digits: &str| digits.parse::<Int>().expect("decimal digits");
        assert_eq!(
            sha256_int(""),
            int("102987336249554097029535212322581322789799900648198034993379397001115665086549")
        );
        assert_eq!(
            sha256_int("abc"),
            int("84342368487090800366523834928142263660104883695016514377462985829716817089965")
        );
        assert_eq!(
            sha256_int("héllo"),
            int("27266598955776302384162412470401681156362214092355812932576774604444209152377")
        );
    }

    #[test]
    fn repeat_checks_exact_bounds_before_converting() {
        let max = Int::from(isize::MAX as usize);
        let over = &max + &Int::ONE;
        assert_eq!(repeat_count("x", &max), Some(isize::MAX as usize));
        assert_eq!(repeat_count("x", &over), None);
        assert_eq!(repeat_count("", &over), Some(0));
        assert_eq!(repeat_count("x", &-&over), Some(0));
        assert_eq!(
            Primitive::StringRepeat
                .evaluate(&[ScalarValue::String("x".into()), ScalarValue::Int(over),]),
            Err(ConstEvalError::Undefined),
        );
    }

    #[test]
    fn constant_primitives_decline_results_over_the_size_limit() {
        let exactly = MAX_FOLDED_BYTES;
        let args = |n| {
            [
                ScalarValue::String("x".into()),
                ScalarValue::Int(Int::from(n)),
            ]
        };
        assert!(Primitive::StringRepeat.evaluate(&args(exactly)).is_ok());
        assert_eq!(
            Primitive::StringRepeat.evaluate(&args(exactly + 1)),
            Err(ConstEvalError::Budget),
        );
        assert_eq!(
            Primitive::StringReplace.evaluate(&[
                ScalarValue::String("xx".into()),
                ScalarValue::String("x".into()),
                ScalarValue::String("a".repeat(exactly).into()),
            ]),
            Err(ConstEvalError::Budget),
        );
    }

    #[test]
    fn floor_remainder_matches_wide_arithmetic() {
        let inputs = [
            i64::MIN,
            i64::MIN + 1,
            -3,
            -1,
            0,
            1,
            3,
            i64::MAX - 1,
            i64::MAX,
        ];
        for a in inputs {
            for b in inputs.into_iter().filter(|b| *b != 0) {
                let (wide_a, wide_b) = (i128::from(a), i128::from(b));
                let q = wide_a / wide_b;
                let r = wide_a % wide_b;
                let floor = if r != 0 && (wide_a < 0) != (wide_b < 0) {
                    q - 1
                } else {
                    q
                };
                assert_eq!(
                    modulo(&Int::from(a), &Int::from(b)),
                    Int::from(wide_a - floor * wide_b)
                );
            }
        }
    }
}
