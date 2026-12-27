import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.CoreCompareLibrary

/-!
  # Storage and comparison calls of Core's block validation on RV64

  Vectors live in blocks of the allocator. A call of the allocator may also
  change free bytes, which no list of ranges can name. The caller learns that
  the bytes in use outside the listed ranges keep their values.

  Checked claims:
  * `leads_new`: `operator new` returns a new block.
  * `leads_delete`: `operator delete` takes a block back.
  * `leads_equalBytes`: `memcmp` returns zero exactly for equal bytes.
  * `leads_handed`: the caller continues after such a call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (AbiEntry Data HeapService heapLibrary)
open CoreSha (Back saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {n al be : Nat} {a b pc : Word} {rs : List (Word × Nat)}
  {out : (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- The function entered in `s` has returned. Bytes in use outside the ranges
`rs` keep their values, and `out` holds of the registers and the memory. -/
structure Handed (H : Heap (Data p)) (s : State) (rs : List (Word × Nat))
    (out : (Nat → Word) → Memory → Prop) (t : State) : Prop extends Back s t where
  /-- The memory that may differ. -/
  keeps : H.Keeps rs s.mem t.mem
  /-- The result. -/
  out : out t.regs t.mem

/-- A called function and the rest of its caller. -/
theorem leads_handed (h : Leads p lib ⟨pc, r, m⟩ (Handed H ⟨pc, r, m⟩ rs out))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap, q 2 = r 2 → Keeps saved q r → H.Keeps rs m heap → out q heap →
      Frozen p m heap → Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨pc, r, m⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨⟨at_, top, kept⟩, changes, out⟩, same⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_
  exact k q heap top kept changes out same

/-- Fill in the values that unification has found in the type of a fact. -/
elab "rv_settle " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let fact ← Lean.Elab.Tactic.getFVarId h
  let type ← Lean.instantiateMVars (← fact.getType)
  Lean.Elab.Tactic.replaceMainGoal
    [← (← Lean.Elab.Tactic.getMainGoal).replaceLocalDeclDefEq fact type]

/-- Call a function that may use the allocator. The names are those of the new
registers and the new memory, then of the fact that only writable bytes
changed, of the kept bytes and of the result. -/
syntax "rv_heap " term " with " ident ident ident ident rcasesPat : tactic

macro_rules
  | `(tactic| rv_heap $spec with $q $heap $same $keeps $out) => `(tactic|
    (refine leads_handed (by apply $spec <;> first
       | (simp only [↓readPut, readKnown, subLiteral]; done)
       | rv_side) (by assumption) ?_
     intro $q $heap top kept $keeps out frozen
     have $same := frozen
     rv_settle kept
     try simp only [↓readPut] at top $keeps:ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     revert out
     rintro $out:rcasesPat))

/-- A part of a range in use is in use. -/
theorem taken_part {k : Nat} (h : H.Owned m a n) (part : Part (b, k) (a, n)) : H.Owned m b k :=
  fun _ lt => h.hit (r := (a, n)) (part _ (hits_offset lt))

/-- A range that the program never writes keeps its bytes. -/
theorem fixed_copy (same : Frozen p m heap) (fixed : Fixed p.writable (a, n)) :
    Copy m heap a a n := fun _ lt => same _ (fixed _ (hits_offset lt))

/-- Changes to writable ranges keep the bytes that the program never writes. -/
theorem changes_frozen (h : Changes rs m heap) (own : ∀ q ∈ rs, Span p.writable q.1 q.2) :
    Frozen p m heap := fun x fixed => h x fun q mem => Nat.not_lt.mp fun hit => by
  obtain ⟨i, lt, rfl⟩ := Hits.offset (r := q) hit
  exact fixed ((own q mem).2 i lt)

/-- A return through the link register with the caller's registers. -/
theorem handed_back {x : Word} (link : (r 1).toNat % 2 = 0) (at_ : x = r 1) (top : u 2 = r 2)
    (kept : Keeps saved u r) (keeps : H.Keeps rs m heap) (ok : out u heap) :
    Leads p lib ⟨x &&& 18446744073709551614#64, u, heap⟩ (Handed H ⟨pc, r, m⟩ rs out) := by
  refine .done ⟨⟨?_, top, kept⟩, keeps, ok⟩
  subst at_
  exact Symbolic.even_target _ link

/-- Replace the memory by a variable of which only the listed facts are known. -/
theorem leads_pause {known : Memory → Prop} (now : known m)
    (k : ∀ heap, known heap → Leads p lib ⟨pc, r, heap⟩ post) : Leads p lib ⟨pc, r, m⟩ post :=
  k m now

/-- A range in use that is clear of the changes keeps its bytes. -/
theorem keeps_copy (h : H.Keeps rs m heap) (own : H.Owned m a n)
    (gap : ∀ r ∈ rs, Apart r (a, n)) : Copy m heap a a n := fun _ lt =>
  h.byte own (fun r mem => (gap r mem).reads) lt

/-- The conditions of the calling convention. -/
theorem abi_entry (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (pc : Word) :
    AbiEntry p 4096 ⟨pc, r, m⟩ := by
  refine ⟨?_, link, stack.read, stack.write⟩
  have := stack.aligned
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
  omega

/-- A call of `operator new`. -/
theorem leads_new (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (size : r 10 = BitVec.ofNat 64 n) (some : 0 < n) (small : n ≤ largeLimit)
    (room : ∃ k, H.room m (k + units n)) :
    Leads p lib ⟨8750862#64, r, m⟩ (Handed H ⟨8750862#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q heap => H.Grant [(r 2 - 4096#64, 4096)] m heap n (q 10)) := by
  have count : (r 10).toNat = n := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold largeLimit at small; omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨8750862#64, r, m⟩ ⟨.new, rfl, abi_entry link stack _, by
    change 0 < (r 10).toNat ∧ (r 10).toNat ≤ largeLimit ∧ ∃ k, H.room m (k + units (r 10).toNat)
    rw [count]
    exact ⟨some, small, room⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have grant : H.Grant [(r 2 - 4096#64, 4096)] m t.mem (r 10).toNat (t.regs 10) := effect .new rfl
  rw [count] at grant
  exact ⟨back, grant.keeps, grant⟩

/-- A call of `operator delete` with the size of the block. -/
theorem leads_delete (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (size : r 11 = BitVec.ofNat 64 n) (small : n < 2 ^ 64) (block : H.block m (r 10) n) :
    Leads p lib ⟨8745470#64, r, m⟩ (Handed H ⟨8745470#64, r, m⟩
      [(r 10, n), (r 2 - 4096#64, 4096)]
      fun _ heap => H.Release [(r 2 - 4096#64, 4096)] m heap (r 10) n) := by
  have count : (r 11).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨ready, live, allowed⟩ := cover ⟨8745470#64, r, m⟩ ⟨.delete, rfl,
    abi_entry link stack _, by
    change H.block m (r 10) (r 11).toNat
    rwa [count]⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have release : H.Release [(r 2 - 4096#64, 4096)] m t.mem (r 10) (r 11).toNat :=
    effect .delete rfl
  rw [count] at release
  exact ⟨back, release.keeps, release⟩

/-- A call of `memcmp`. -/
theorem leads_equalBytes (cover : lib.Covers (compareLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (size : r 12 = BitVec.ofNat 64 n) (small : n < 2 ^ 64) (left : Shown p.readable al (r 10, n))
    (right : Shown p.readable be (r 11, n)) (one : Apart (r 2 - 4096#64, 4096) (r 10, n))
    (two : Apart (r 2 - 4096#64, 4096) (r 11, n)) :
    Leads p lib ⟨396688#64, r, m⟩ (Returned ⟨396688#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q _ => (q 10 = 0#64 ↔ Copy m m (r 10) (r 11) n) ∧
        ((q 10).setWidth 32).signExtend 64 = q 10) := by
  have count : (r 12).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have entry := abi_entry (m := m) link stack 396688#64
  obtain ⟨ready, live, allowed⟩ := cover ⟨396688#64, r, m⟩ ⟨rfl,
    ⟨entry.aligned, entry.link, entry.scratch⟩, by
    simp only [count]
    exact ⟨left.read, right.read, one.reads, two.reads⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, response, wide⟩ := allowed t reply
  refine ⟨back, changes, ?_, wide⟩
  have zero := Core.Memcmp.Result.zero response
  simp only [count] at zero
  rw [BitVec.truncate_eq_setWidth] at zero wide
  refine ⟨fun is => ?_, fun same => ?_⟩
  · have all := zero.mp (by rw [show t.regs 10 = 0#64 from is]; rfl)
    intro i lt
    have := congrArg (·[i]?) all
    simp only [Core.Memcmp.bytes, List.getElem?_ofFn, lt, dite_true, Option.some.injEq] at this
    exact congrArg UInt8.toBitVec this
  · have := zero.mpr (by
      simp only [Core.Memcmp.bytes]
      exact congrArg List.ofFn (funext fun i => congrArg UInt8.ofBitVec (same i.val i.isLt)))
    change t.regs 10 = 0#64
    rw [← wide, this]
    rfl

end BtcLean.Impl.ISA.RV64.Chain
