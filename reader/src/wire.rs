//! A mathematical record is a mapping from each field name to one value.
use serde::de::{DeserializeOwned, Error, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};
use std::collections::HashSet;
use std::fmt;

struct Fields;

impl<'de> Deserialize<'de> for Fields {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct Check;
        impl<'de> Visitor<'de> for Check {
            type Value = Fields;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a JSON value with unique object keys")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Fields, M::Error> {
                let mut names = HashSet::new();
                while let Some(key) = map.next_key::<String>()? {
                    if !names.insert(key.clone()) {
                        return Err(M::Error::custom(format!("Repeated JSON field '{key}'.")));
                    }
                    map.next_value::<Fields>()?;
                }
                Ok(Fields)
            }
            fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> Result<Fields, S::Error> {
                while seq.next_element::<Fields>()?.is_some() {}
                Ok(Fields)
            }
            fn visit_bool<E>(self, _: bool) -> Result<Fields, E> {
                Ok(Fields)
            }
            fn visit_i64<E>(self, _: i64) -> Result<Fields, E> {
                Ok(Fields)
            }
            fn visit_u64<E>(self, _: u64) -> Result<Fields, E> {
                Ok(Fields)
            }
            fn visit_f64<E>(self, _: f64) -> Result<Fields, E> {
                Ok(Fields)
            }
            fn visit_str<E>(self, _: &str) -> Result<Fields, E> {
                Ok(Fields)
            }
            fn visit_unit<E>(self) -> Result<Fields, E> {
                Ok(Fields)
            }
        }
        de.deserialize_any(Check)
    }
}

pub fn validate(bytes: &[u8]) -> Result<(), serde_json::Error> {
    serde_json::from_slice::<Fields>(bytes).map(|_| ())
}

pub fn parse<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, serde_json::Error> {
    validate(bytes)?;
    serde_json::from_slice(bytes)
}
