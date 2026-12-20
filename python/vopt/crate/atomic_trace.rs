//! vopt: reviewed, trusted wrappers for atomic operations (the "same atomic trace" model).
//!
//! Proof copies route every atomic operation through these wrappers. Each call appends one
//! event (which atomic, which operation, its arguments and orderings) to a ghost `Trace`, and
//! what it returns is `resp(history)`: an arbitrary, unknown function of the events so far.
//! A changed function's frozen contract pins the events it appends and its result in terms of
//! `resp`, so a proved candidate performs the same atomic operations, in the same order, with
//! the same arguments, and computes the same results from the same responses. Other threads
//! only see a thread through its atomic operations, so no interleaving can tell them apart.
//!
//! The wrappers are erased back to the plain atomic calls (`x.vopt_load(o, ..)` -> `x.load(o)`)
//! for the erasure check and the final patch. This file must not be edited.
#![allow(unused)]
use vstd::prelude::*;
use core::sync::atomic::*;

verus! {

pub enum AOp {
    Load,
    Store,
    Swap,
    FetchAdd,
    FetchSub,
    FetchAnd,
    FetchNand,
    FetchOr,
    FetchXor,
    FetchMax,
    FetchMin,
    CompareExchange,
    CompareExchangeWeak,
}

/// The identity of an atomic object (unknown: two different objects can never be proved equal).
pub uninterp spec fn atom_id<A>(a: &A) -> int;

/// An ordering, as a number (unknown: two different orderings can never be proved equal).
pub uninterp spec fn ord_id(o: Ordering) -> int;

pub ghost struct AEvent {
    pub atom: int,
    pub op: AOp,
    pub ord: int,
    pub ord2: int,
    pub a: int,
    pub b: int,
}

pub open spec fn ev(atom: int, op: AOp, ord: int, ord2: int, a: int, b: int) -> AEvent {
    AEvent { atom, op, ord, ord2, a, b }
}

/// What the environment answers to the next operation, given everything this call did so far.
pub uninterp spec fn resp<T>(history: Seq<AEvent>) -> T;

/// The events of one call (created only by `Trace::new`, only in a shim; see the task).
pub tracked struct Trace {
    ghost ev: Seq<AEvent>,
}

impl Trace {
    pub closed spec fn vopt_events(&self) -> Seq<AEvent> {
        self.ev
    }

    pub proof fn new() -> (tracked t: Trace)
        ensures
            t.vopt_events() == Seq::<AEvent>::empty(),
    {
        Trace { ev: Seq::empty() }
    }
}

pub trait VoptAtomic: Sized {
    type V;

    spec fn val(v: Self::V) -> int;

    fn vopt_load(&self, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::Load, ord_id(o), ord_id(o), 0, 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_store(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::Store, ord_id(o), ord_id(o), Self::val(v), 0)),
    ;

    fn vopt_swap(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::Swap, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_compare_exchange(&self, current: Self::V, new: Self::V, success: Ordering, failure: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Result<Self::V, Self::V>)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::CompareExchange, ord_id(success), ord_id(failure), Self::val(current), Self::val(new))),
            r == resp::<Result<Self::V, Self::V>>(old(t).vopt_events()),
    ;

    fn vopt_compare_exchange_weak(&self, current: Self::V, new: Self::V, success: Ordering, failure: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Result<Self::V, Self::V>)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::CompareExchangeWeak, ord_id(success), ord_id(failure), Self::val(current), Self::val(new))),
            r == resp::<Result<Self::V, Self::V>>(old(t).vopt_events()),
    ;

    fn vopt_fetch_and(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchAnd, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_fetch_nand(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchNand, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_fetch_or(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchOr, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_fetch_xor(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchXor, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;
}

/// Integer atomics also have fetch_add/sub/max/min.
pub trait VoptAtomicInt: VoptAtomic {
    fn vopt_fetch_add(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchAdd, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_fetch_sub(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchSub, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_fetch_max(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchMax, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;

    fn vopt_fetch_min(&self, v: Self::V, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Self::V)
        ensures
            final(t).vopt_events() == old(t).vopt_events().push(ev(atom_id(self), AOp::FetchMin, ord_id(o), ord_id(o), Self::val(v), 0)),
            r == resp::<Self::V>(old(t).vopt_events()),
    ;
}

macro_rules! vopt_atomic_common {
    ($at:ty, $v:ty) => {
        verus! {
        impl VoptAtomic for $at {
            type V = $v;
            open spec fn val(v: $v) -> int { v as int }
            #[verifier::external_body]
            fn vopt_load(&self, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.load(o) }
            #[verifier::external_body]
            fn vopt_store(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) { self.store(v, o) }
            #[verifier::external_body]
            fn vopt_swap(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.swap(v, o) }
            #[verifier::external_body]
            fn vopt_compare_exchange(&self, current: $v, new: $v, success: Ordering, failure: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Result<$v, $v>) { self.compare_exchange(current, new, success, failure) }
            #[verifier::external_body]
            fn vopt_compare_exchange_weak(&self, current: $v, new: $v, success: Ordering, failure: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Result<$v, $v>) { self.compare_exchange_weak(current, new, success, failure) }
            #[verifier::external_body]
            fn vopt_fetch_and(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_and(v, o) }
            #[verifier::external_body]
            fn vopt_fetch_nand(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_nand(v, o) }
            #[verifier::external_body]
            fn vopt_fetch_or(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_or(v, o) }
            #[verifier::external_body]
            fn vopt_fetch_xor(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_xor(v, o) }
        }
        }
    };
}

macro_rules! vopt_atomic_int {
    ($at:ty, $v:ty) => {
        vopt_atomic_common!($at, $v);
        verus! {
        impl VoptAtomicInt for $at {
            #[verifier::external_body]
            fn vopt_fetch_add(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_add(v, o) }
            #[verifier::external_body]
            fn vopt_fetch_sub(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_sub(v, o) }
            #[verifier::external_body]
            fn vopt_fetch_max(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_max(v, o) }
            #[verifier::external_body]
            fn vopt_fetch_min(&self, v: $v, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: $v) { self.fetch_min(v, o) }
        }
        }
    };
}

} // verus!

vopt_atomic_int!(AtomicU8, u8);
vopt_atomic_int!(AtomicU16, u16);
vopt_atomic_int!(AtomicU32, u32);
vopt_atomic_int!(AtomicU64, u64);
vopt_atomic_int!(AtomicUsize, usize);
vopt_atomic_int!(AtomicI8, i8);
vopt_atomic_int!(AtomicI16, i16);
vopt_atomic_int!(AtomicI32, i32);
vopt_atomic_int!(AtomicI64, i64);
vopt_atomic_int!(AtomicIsize, isize);

verus! {

impl VoptAtomic for AtomicBool {
    type V = bool;
    open spec fn val(v: bool) -> int { if v { 1 } else { 0 } }
    #[verifier::external_body]
    fn vopt_load(&self, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: bool) { self.load(o) }
    #[verifier::external_body]
    fn vopt_store(&self, v: bool, o: Ordering, Tracked(t): Tracked<&mut Trace>) { self.store(v, o) }
    #[verifier::external_body]
    fn vopt_swap(&self, v: bool, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: bool) { self.swap(v, o) }
    #[verifier::external_body]
    fn vopt_compare_exchange(&self, current: bool, new: bool, success: Ordering, failure: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Result<bool, bool>) { self.compare_exchange(current, new, success, failure) }
    #[verifier::external_body]
    fn vopt_compare_exchange_weak(&self, current: bool, new: bool, success: Ordering, failure: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: Result<bool, bool>) { self.compare_exchange_weak(current, new, success, failure) }
    #[verifier::external_body]
    fn vopt_fetch_and(&self, v: bool, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: bool) { self.fetch_and(v, o) }
    #[verifier::external_body]
    fn vopt_fetch_nand(&self, v: bool, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: bool) { self.fetch_nand(v, o) }
    #[verifier::external_body]
    fn vopt_fetch_or(&self, v: bool, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: bool) { self.fetch_or(v, o) }
    #[verifier::external_body]
    fn vopt_fetch_xor(&self, v: bool, o: Ordering, Tracked(t): Tracked<&mut Trace>) -> (r: bool) { self.fetch_xor(v, o) }
}

} // verus!
