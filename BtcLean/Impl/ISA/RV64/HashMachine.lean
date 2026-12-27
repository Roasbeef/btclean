import BtcLean.Impl.ISA.RV64.GoHash160.Hash
import BtcLean.Impl.ISA.RV64.GoRuntimeHash
import BtcLean.Impl.ISA.RV64.GoSha1.Single
import BtcLean.Impl.ISA.RV64.HashProgram
import BtcLean.Impl.ISA.RV64.HashRanges
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The code of btcd's hash functions on RV64 meets their contracts

  The hash functions with one argument need no runtime call. They store the digest above the
  stack pointer of the caller.

  Checked claims:
  * From a legal call of Sum256, sha1.Sum, Ripemd160 or Hash160 the linked code returns with the
    reply of the specification.
-/

namespace BtcLean.Impl.ISA.RV64.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)
open HashRanges
open Wide

variable {p : Permissions} {A : GoBump writerAssert} {lib : Library} {s t : State}
  {I : Word → Prop} {start : Memory} {depth top n k l c : Nat} {digest : List UInt8}
  {post : State → Prop}

/-- No calls. -/
def idle : Library := ⟨fun _ => False, fun _ _ => False⟩

/-- Nothing changes without a call. -/
theorem idle_frozen : ∀ s t, idle.ready s → idle.reply s t → Frozen p s.mem t.mem :=
  fun _ _ no => no.elim

/-- A run without calls is a run with every library. -/
theorem alone (h : Leads p idle s post) : Leads p lib s post :=
  h.implement idle_frozen fun _ no => no.elim

/-- An even return address. -/
theorem link_even {a : Word} (h : a &&& ~~~1 = a) : a.toNat % 2 = 0 := by
  have bit : a &&& 1 = 0 := by bv_decide
  have nat := congrArg BitVec.toNat bit
  rwa [BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod] at nat

/-- The capacity of a slice as a number. -/
theorem cap_eq (a : Word) : a = BitVec.ofNat 64 a.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Four ranges without common addresses. -/
theorem four {a b c d : Word × Nat} (ab : Apart a b) (ac : Apart a c) (ad : Apart a d)
    (bc : Apart b c) (bd : Apart b d) (cd : Apart c d) : List.Pairwise Apart [a, b, c, d] := by
  simp [List.pairwise_cons, *]

/-- Three ranges without common addresses. -/
theorem three {a b c : Word × Nat} (ab : Apart a b) (ac : Apart a c) (bc : Apart b c) :
    List.Pairwise Apart [a, b, c] := by
  simp [List.pairwise_cons, *]

/-- Changes of ranges that can be written leave all other bytes alone. -/
theorem fixed_of {rs : List (Word × Nat)} {m heap : Memory} (h : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : ∀ x, ¬p.writable x → heap x = m x :=
  Frozen.changes h own

/-- Execution is at only one entry. -/
theorem other {P : Prop} {a b : Word} (pc : s.pc = a) (ne : a ≠ b) : s.pc = b → P :=
  fun h => absurd (pc.symm.trans h) ne

/-- The return of a function that stored a digest. -/
private theorem stored (f : GoFrame p A.strict ⟨s.regs 2, depth, top⟩ (s.regs 27) I start s.mem)
    (marks : A.marks) (deep : n ≤ depth) (even : n % 8 = 0) (fits : 8 + l ≤ top) (le : k ≤ l)
    (few : c < 2 ^ 64)
    (done : GoReturned s [(s.regs 2 - BitVec.ofNat 64 n, n), (s.regs 2 + 8#64, k),
      (s.regs 27 + 216#64, 1)] (fun _ out => slice out (s.regs 2 + 8#64) c = digest) t) :
    Back s t ∧ (∀ x, ¬p.writable x → ¬A.strict.records x → t.mem x = s.mem x) ∧
      Stamped p A.strict l c digest s t := by
  obtain ⟨pc, sp, g, changes, bytes⟩ := done
  refine ⟨⟨pc, sp, g⟩, fun x no _ => fixed_of changes ?_ x no, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(below f deep even).write, (args f (by omega)).write, (flag f marks).write⟩
  · rw [Core.Sha.argument_slice, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt few]
    exact bytes
  · refine (effect (rs := [(s.regs 2 + 8#64, k)]) f marks deep (changes.mono ?_)
      fun x mine => Runtime.slot_off (off := 8) f (by dsimp only; omega) mine).mono fun r mem => ?_
    · simp
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, List.mem_singleton_self _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- The code of a hash function with one argument returns with the reply of the specification. -/
theorem leads_single (prog : HashProgram p s.mem) (marks : A.marks)
    (entry : s.pc = btcdRV64Sha256Base ∨ s.pc = btcdRV64Ripemd160Base ∨
      s.pc = btcdRV64Sha1SumBase ∨ s.pc = btcdRV64Hash160Base)
    (slots : 56 ≤ top ∧ (s.pc = btcdRV64Sha256Base → 64 ≤ top))
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (f : GoFrame p A.strict ⟨s.regs 2, depth, top⟩ (s.regs 27) I start s.mem)
    (fits : n < 2 ^ 61) (size : s.regs 11 = word n) (room : n ≤ (s.regs 12).toNat)
    (legal : (s.regs 12).toNat < 2 ^ 63)
    (source : Source p A.strict ⟨s.regs 2, depth, top⟩ s.mem (s.regs 10) n)
    (deep : 840 ≤ depth) : Leads p lib s (HashReplied p A.strict s) := by
  have link := link_even even
  have src : Shown p.readable 1 (s.regs 10, n) := ⟨Nat.mod_one _, source.1⟩
  have count : slice s.mem (s.regs 10) n = sliced s 10 11 := by
    rw [sliced, Core.Sha.argument_slice, size, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have apart {k l : Nat} (deep : k ≤ depth) (fits : 8 + l ≤ top) :
      Apart (s.regs 2 - BitVec.ofNat 64 k, k) (s.regs 2 + 8#64, l) ∧
        Apart (s.regs 2 - BitVec.ofNat 64 k, k) (s.regs 27 + 16#64, 8) ∧
        Apart (s.regs 2 - BitVec.ofNat 64 k, k) (s.regs 27 + 216#64, 1) ∧
        Apart (s.regs 2 + 8#64, l) (s.regs 27 + 16#64, 8) ∧
        Apart (s.regs 2 + 8#64, l) (s.regs 27 + 216#64, 1) ∧
        Apart (s.regs 10, n) (s.regs 2 - BitVec.ofNat 64 k, k) ∧
        Apart (s.regs 10, n) (s.regs 2 + 8#64, l) :=
    ⟨below_args f deep fits, below_apart f (guard_off f) deep, (flag_apart f marks deep fits).1,
      args_apart f (guard_off f) fits, (flag_apart f marks deep fits).2,
      (below_apart f (hits_span source.2.2) deep).symm,
      (args_apart f (hits_span source.2.2) fits).symm⟩
  have mark : Apart (s.regs 10, n) (s.regs 27 + 216#64, 1) :=
    safe_apart f marks (hits_span source.2.1)
  obtain ⟨pc, r, m⟩ := s
  dsimp only at *
  rcases entry with rfl | rfl | rfl | rfl
  · obtain ⟨ab, ac, ad, bc, bd, sa, sb⟩ := apart (k := 720) (l := 56) (by omega)
      (by have := slots.2 rfl; omega)
    refine (alone (GoSha256.leads_single prog.hash160.sha idle_frozen {
      link := link
      stack := below f (by omega) (by decide)
      args := HashRanges.args f (by have := slots.2 rfl; omega)
      guard := guard f
      flag := flag f marks
      room := HashRanges.room f rfl rfl (by omega)
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := four ab ac ad bc bd guard_flag
      spare := four sa sb mark ab ad bd })).mono fun t done => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (l := 56) f marks (by omega) (by decide)
      (by have := slots.2 rfl; omega) le_rfl (by decide) done
    rw [count] at stamp
    exact {
      back := back
      fixed := fixed
      write := other (a := btcdRV64Sha256Base) rfl (by decide)
      sum := other (a := btcdRV64Sha256Base) rfl (by decide)
      sha256 := fun _ => stamp
      ripemd160 := other (a := btcdRV64Sha256Base) rfl (by decide)
      sha1 := other (a := btcdRV64Sha256Base) rfl (by decide)
      hash160 := other (a := btcdRV64Sha256Base) rfl (by decide) }
  · obtain ⟨ab, ac, ad, bc, bd, sa, sb⟩ := apart (k := 600) (l := 32) (by omega) (by omega)
    refine (alone (GoRipemd160.leads_single prog.hash160.ripemd idle_frozen {
      link := link
      stack := below f (by omega) (by decide)
      args := HashRanges.args f (by omega)
      guard := guard f
      room := HashRanges.room f rfl rfl (by omega)
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := three ab ac bc
      spare := three sa sb ab })).mono fun t done => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (n := 600) (k := 32) (l := 48) f marks (by omega)
      (by decide)
      (by omega) (by decide) (by decide)
      { done with changes := done.changes.mono (by simp) }
    rw [count] at stamp
    exact {
      back := back
      fixed := fixed
      write := other (a := btcdRV64Ripemd160Base) rfl (by decide)
      sum := other (a := btcdRV64Ripemd160Base) rfl (by decide)
      sha256 := other (a := btcdRV64Ripemd160Base) rfl (by decide)
      ripemd160 := fun _ => stamp
      sha1 := other (a := btcdRV64Ripemd160Base) rfl (by decide)
      hash160 := other (a := btcdRV64Ripemd160Base) rfl (by decide) }
  · obtain ⟨ab, ac, ad, bc, bd, sa, sb⟩ := apart (k := 464) (l := 32) (by omega) (by omega)
    refine (alone (GoSha1.leads_single prog.sha1 idle_frozen {
      link := link
      stack := below f (by omega) (by decide)
      args := HashRanges.args f (by omega)
      guard := guard f
      room := HashRanges.room f rfl rfl (by omega)
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := three ab ac bc
      spare := three sa sb ab })).mono fun t done => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (n := 464) (k := 32) (l := 48) f marks (by omega)
      (by decide)
      (by omega) (by decide) (by decide)
      { done with changes := done.changes.mono (by simp) }
    rw [count] at stamp
    exact {
      back := back
      fixed := fixed
      write := other (a := btcdRV64Sha1SumBase) rfl (by decide)
      sum := other (a := btcdRV64Sha1SumBase) rfl (by decide)
      sha256 := other (a := btcdRV64Sha1SumBase) rfl (by decide)
      ripemd160 := other (a := btcdRV64Sha1SumBase) rfl (by decide)
      sha1 := fun _ => stamp
      hash160 := other (a := btcdRV64Sha1SumBase) rfl (by decide) }
  · obtain ⟨ab, ac, ad, bc, bd, sa, sb⟩ := apart (k := 840) (l := 32) (by omega) (by omega)
    refine (alone (GoHash160.leads_hash160 prog.hash160 idle_frozen {
      link := link
      stack := below f (by omega) (by decide)
      args := HashRanges.args f (by omega)
      guard := guard f
      flag := flag f marks
      room := HashRanges.room f rfl rfl (by omega)
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := four ab ac ad bc bd guard_flag
      spare := four sa sb mark ab ad bd })).mono fun t done => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (k := 32) (l := 48) f marks (by omega)
      (by decide)
      (by omega) (by decide) (by decide) done
    rw [count] at stamp
    exact {
      back := back
      fixed := fixed
      write := other (a := btcdRV64Hash160Base) rfl (by decide)
      sum := other (a := btcdRV64Hash160Base) rfl (by decide)
      sha256 := other (a := btcdRV64Hash160Base) rfl (by decide)
      ripemd160 := other (a := btcdRV64Hash160Base) rfl (by decide)
      sha1 := other (a := btcdRV64Hash160Base) rfl (by decide)
      hash160 := fun _ => stamp }

end BtcLean.Impl.ISA.RV64.HashMachine
