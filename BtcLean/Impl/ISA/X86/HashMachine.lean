import BtcLean.Impl.ISA.X86.GoHash160.Hash
import BtcLean.Impl.ISA.X86.GoSha1.Single
import BtcLean.Impl.ISA.X86.HashProgram
import BtcLean.Impl.ISA.X86.HashRanges
import BtcLean.Impl.ISA.X86.HashReplied
import BtcLean.Impl.ISA.X86.Wide.Direction
import BtcLean.Impl.ISA.X86.Wide.Services

/-!
  # The code of btcd's hash functions on x86-64 meets their contracts

  The hash functions with one argument need no runtime call. They store the digest above the
  return address.

  Checked claims:
  * From a legal call of Sum256, sha1.Sum, Ripemd160 or Hash160 the linked code returns with the
    reply of the specification.
-/

namespace BtcLean.Impl.ISA.X86.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.HashRanges (below args guard flag below_apart args_apart below_args
  guard_off flag_apart safe_apart guard_flag hits_span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)
open HashRanges
open Wide

variable {p : Permissions} {H : GoHeap} {lib : Library} {s t : State} {I : Word → Prop}
  {start : Memory} {depth top n k l c : Nat} {digest : List UInt8} {post : State → Prop}

/-- No calls. -/
def idle : Library := ⟨fun _ => False, fun _ _ => False⟩

/-- Nothing changes without a call. -/
theorem idle_frozen : ∀ s t, idle.ready s → idle.reply s t →
    RV64.Wide.Frozen (user p) s.mem t.mem := fun _ _ no => no.elim

/-- A run without calls is a run with every library, and it keeps the direction flag. -/
theorem alone (h : Leads p idle s post) :
    Leads p lib s fun t => post t ∧ t.regs 48 = s.regs 48 :=
  (h.straight fun _ _ no => no.elim).implement idle_frozen (fun _ _ no => no.elim)
    fun _ no => no.elim

/-- The capacity of a slice as a number. -/
theorem cap_eq (a : Word) : a = BitVec.ofNat 64 a.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Three ranges without common addresses. -/
theorem three {a b c : Word × Nat} (ab : Apart a b) (ac : Apart a c) (bc : Apart b c) :
    List.Pairwise Apart [a, b, c] := by
  simp [List.pairwise_cons, *]

/-- Two ranges without common addresses. -/
theorem two {a b : Word × Nat} (ab : Apart a b) : List.Pairwise Apart [a, b] := by
  simp [List.pairwise_cons, *]

/-- Execution is at only one entry. -/
theorem other {P : Prop} {a b : Word} (pc : s.pc = a) (ne : a ≠ b) : s.pc = b → P :=
  fun h => absurd (pc.symm.trans h) ne

/-- The control state after a return. -/
theorem returned_back {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop}
    (zero : s.regs 46 = 0 ∧ s.regs 47 = 0) (done : Returned savedGo s rs out t) : Back s t :=
  ⟨done.pc, done.top, done.kept 14 (by decide), (done.kept 46 (by decide)).trans zero.1,
    (done.kept 47 (by decide)).trans zero.2⟩

/-- The return of a function that stored a digest. -/
private theorem stored (u : X86.Canonical p)
    (f : GoFrame p H ⟨s.regs 4, depth, top⟩ (s.regs 14) I start s.mem)
    (marks : H.marks) (low : ∀ x, H.records x → x.toNat < H.floor)
    (zero : s.regs 46 = 0 ∧ s.regs 47 = 0) (deep : n ≤ depth) (even : n % 8 = 0)
    (fits : 8 + l ≤ top) (le : k ≤ l) (few : c < 2 ^ 64)
    (done : Returned savedGo s [(s.regs 4 - BitVec.ofNat 64 n, n), (s.regs 4 + 8#64, k),
      (s.regs 14 + 216#64, 1)] (fun _ out => slice out (s.regs 4 + 8#64) c = digest) t) :
    Back s t ∧ (∀ x, ¬p.writable x → ¬H.records x → t.mem x = s.mem x) ∧
      Stamped p H l c digest s t := by
  have g := frame u f
  refine ⟨returned_back zero done, fun x no _ => ?_, ?_, ?_⟩
  · refine frozen_changes (p := p) done.changes ?_ x fun write => no write.2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨(below g deep even).write, (args g (by omega)).write, (flag g marks).write⟩
  · rw [Core.Sha.argument_slice, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt few]
    exact done.out
  · refine (effect (rs := [(s.regs 4 + 8#64, k)]) f marks low deep (done.changes.mono ?_)
      fun x mine => ?_).mono fun r mem => ?_
    · simp
    · intro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact f.held.off_high (off := 8) (f.held.records x mine) (by dsimp only; omega)
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, List.mem_singleton_self _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- The code of a hash function with one argument returns with the reply of the specification. -/
theorem leads_single (u : X86.Canonical p)
    (prog : HashProgram p s.fsBase (s.regs 14) s.mem) (marks : H.marks)
    (low : ∀ x, H.records x → x.toNat < H.floor) (df : Forward s.regs)
    (entry : s.pc = btcdAMD64Sha256Base ∨ s.pc = btcdAMD64Ripemd160Base ∨
      s.pc = btcdAMD64Sha1SumBase ∨ s.pc = btcdAMD64Hash160Base)
    (slots : 56 ≤ top ∧ (s.pc = btcdAMD64Sha256Base → 64 ≤ top))
    (zero : s.regs 46 = 0 ∧ s.regs 47 = 0)
    (canonical : (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47)
    (f' : GoFrame p H ⟨s.regs 4, depth, top⟩ (s.regs 14) I start s.mem)
    (fits : n < 2 ^ 61) (size : s.regs 3 = word n) (room : n ≤ (s.regs 1).toNat)
    (legal : (s.regs 1).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, top⟩ s.mem (s.regs 0) n)
    (deep : 1192 ≤ depth) : Leads p lib s (HashReplied p H s) := by
  have f := frame u f'
  have src : Shown (reads p) 1 (s.regs 0, n) := ⟨Nat.mod_one _, u.read source.1⟩
  have count : slice s.mem (s.regs 0) n = sliced s 0 3 := by
    rw [sliced, Core.Sha.argument_slice, size, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have apart {k l : Nat} (deep : k ≤ depth) (fits : 8 + l ≤ top) :
      Apart (s.regs 4 - BitVec.ofNat 64 k, k + (8 + l)) (s.regs 14 + 16#64, 8) ∧
        Apart (s.regs 4 - BitVec.ofNat 64 k, k + (8 + l)) (s.regs 14 + 216#64, 1) ∧
        Apart (s.regs 0, n) (s.regs 4 - BitVec.ofNat 64 k, k + (8 + l)) :=
    ⟨whole_apart f (guard_off f) deep fits, whole_flag f marks deep fits,
      (whole_apart f (hits_span source.2.2) deep fits).symm⟩
  have mark : Apart (s.regs 0, n) (s.regs 14 + 216#64, 1) :=
    safe_apart f marks (hits_span source.2.1)
  obtain ⟨pc, r, g, m, fs⟩ := s
  dsimp only at *
  rcases entry with rfl | rfl | rfl | rfl
  · have wide := slots.2 rfl
    obtain ⟨ab, ac, sa⟩ := apart (k := 1064) (l := 56) (by omega) (by omega)
    refine (alone (GoSha256.leads_single prog.hash160.sha idle_frozen {
      link := canonical
      df := df
      zeroLow := zero.1
      zeroHigh := zero.2
      stack := below f (by omega) (by decide)
      top := HashRanges.link f (by omega)
      args := args f (by omega)
      guard := guard f
      flag := flag f marks
      room := HashRanges.room f rfl rfl (by omega)
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := three ab ac guard_flag
      spare := three sa mark ac })).mono fun t ⟨done, turn⟩ => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (l := 56) u f' marks low zero (by omega) (by decide)
      (by omega) le_rfl (by decide) done
    rw [count] at stamp
    exact {
      back := back
      still := ⟨done.tls, turn⟩
      fixed := fixed
      write := other (a := btcdAMD64Sha256Base) rfl (by decide)
      sum := other (a := btcdAMD64Sha256Base) rfl (by decide)
      sha256 := fun _ => stamp
      ripemd160 := other (a := btcdAMD64Sha256Base) rfl (by decide)
      sha1 := other (a := btcdAMD64Sha256Base) rfl (by decide)
      hash160 := other (a := btcdAMD64Sha256Base) rfl (by decide) }
  · obtain ⟨ab, ac, sa⟩ := apart (k := 696) (l := 32) (by omega) (by omega)
    refine (alone (GoRipemd160.leads_single prog.hash160.ripemd idle_frozen {
      link := canonical
      df := df
      zeroLow := zero.1
      zeroHigh := zero.2
      stack := below f (by omega) (by decide)
      top := HashRanges.link f (by omega)
      args := args f (by omega)
      guard := guard f
      room := HashRanges.room f rfl rfl (by omega)
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := two ab
      spare := two sa })).mono fun t ⟨done, turn⟩ => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (n := 696) (k := 32) (l := 48) u f' marks low zero
      (by omega) (by decide) (by omega) (by decide) (by decide)
      { done with changes := done.changes.mono (by simp) }
    rw [count] at stamp
    exact {
      back := back
      still := ⟨done.tls, turn⟩
      fixed := fixed
      write := other (a := btcdAMD64Ripemd160Base) rfl (by decide)
      sum := other (a := btcdAMD64Ripemd160Base) rfl (by decide)
      sha256 := other (a := btcdAMD64Ripemd160Base) rfl (by decide)
      ripemd160 := fun _ => stamp
      sha1 := other (a := btcdAMD64Ripemd160Base) rfl (by decide)
      hash160 := other (a := btcdAMD64Ripemd160Base) rfl (by decide) }
  · obtain ⟨ab, ac, sa⟩ := apart (k := 584) (l := 32) (by omega) (by omega)
    refine (alone (GoSha1.leads_single prog.sha1 idle_frozen {
      link := canonical
      df := df
      zeroLow := zero.1
      zeroHigh := zero.2
      stack := below f (by omega) (by decide)
      top := HashRanges.link f (by omega)
      args := args f (by omega)
      guard := guard f
      room := HashRanges.room f rfl rfl (by omega)
      slot := prog.slot
      routine := prog.routine
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := two ab
      thread := whole_fixed (n := 584) (k := 32) f prog.slotFixed (by omega) (by omega)
      spare := two sa })).mono fun t ⟨done, turn⟩ => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (n := 584) (k := 32) (l := 48) u f' marks low zero
      (by omega) (by decide) (by omega) (by decide) (by decide)
      { done with changes := done.changes.mono (by simp) }
    rw [count] at stamp
    exact {
      back := back
      still := ⟨done.tls, turn⟩
      fixed := fixed
      write := other (a := btcdAMD64Sha1SumBase) rfl (by decide)
      sum := other (a := btcdAMD64Sha1SumBase) rfl (by decide)
      sha256 := other (a := btcdAMD64Sha1SumBase) rfl (by decide)
      ripemd160 := other (a := btcdAMD64Sha1SumBase) rfl (by decide)
      sha1 := fun _ => stamp
      hash160 := other (a := btcdAMD64Sha1SumBase) rfl (by decide) }
  · obtain ⟨ab, ac, sa⟩ := apart (k := 1192) (l := 32) (by omega) (by omega)
    refine (alone (GoHash160.leads_hash160 prog.hash160 idle_frozen {
      link := canonical
      df := df
      zeroLow := zero.1
      zeroHigh := zero.2
      stack := below f (by omega) (by decide)
      top := HashRanges.link f (by omega)
      args := args f (by omega)
      guard := guard f
      flag := flag f marks
      room := HashRanges.room f rfl rfl (by omega)
      src := src
      count := size
      cap := cap_eq _
      fits := room
      small := legal
      total := by omega
      apart := three ab ac guard_flag
      spare := three sa mark ac })).mono fun t ⟨done, turn⟩ => ?_
    obtain ⟨back, fixed, stamp⟩ := stored (k := 32) (l := 48) u f' marks low zero (by omega)
      (by decide) (by omega) (by decide) (by decide) done
    rw [count] at stamp
    exact {
      back := back
      still := ⟨done.tls, turn⟩
      fixed := fixed
      write := other (a := btcdAMD64Hash160Base) rfl (by decide)
      sum := other (a := btcdAMD64Hash160Base) rfl (by decide)
      sha256 := other (a := btcdAMD64Hash160Base) rfl (by decide)
      ripemd160 := other (a := btcdAMD64Hash160Base) rfl (by decide)
      sha1 := other (a := btcdAMD64Hash160Base) rfl (by decide)
      hash160 := fun _ => stamp }

end BtcLean.Impl.ISA.X86.HashMachine
