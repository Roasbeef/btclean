import BtcLean.Impl.ISA.X86.ExecuteRebase
import BtcLean.Impl.ISA.X86.ExecuteWorld
import BtcLean.Impl.ISA.X86.ModelCaller
import BtcLean.Impl.ISA.X86.ModelHashMemory
import BtcLean.Impl.ISA.X86.ModelRegions

/-!
  # The example memory meets the premises of btcd's loop

  The theorems about P2SH assume facts about the code, the stack and the engine
  at the entry of Execute. This module proves the part of them that the loop
  uses.

  Checked claims:
  * The code of the loop is loaded, and the engine, the list and the main stack
    lie outside all frames.
  * The runtime accounts for the stack area, the engine and the main stack.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (roots)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

variable {body : TxBody} {i k n depth : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {a x : Word} {protect : Word → Prop} {m : Memory}
  {mark : Bool}

/-- An object among the first words of the arena is new for the callers. -/
private theorem placed (busy : ∀ x, protect x → Busy k x) (few : 8 * k + n ≤ 2 ^ 20) :
    Allocated permissions protect old (spot k) n := by
  have at_ := spot_nat (k := k) (by omega)
  refine ⟨⟨fun zero => ?_, interval (by omega) fun x _ hi => ?_,
    interval (by omega) fun x lo hi mine => ?_⟩, interval (by omega) fun x lo hi => ?_, by omega,
    apart (by omega) (by decide) (.inl ?_)⟩
  · rw [zero] at at_
    change 0 = _ at at_
    omega
  · exact ⟨by omega, show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega⟩
  · have := (busy x mine).1
    omega
  · exact ⟨by omega, show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩
  change _ ≤ 0x7d0000000000
  omega

private theorem busy_roots : ∀ x, roots live (spot 0) (spot 55) x → Busy 61 x :=
  busy_object (k := 55) (n := 48)
    (busy_object (k := 0) (n := 440) (fun _ => busy_live) (by decide)) (by decide)

/-- The loop, the engine and its main stack before the engine is filled in. -/
private theorem first_env (l : Fits body i input sig pk) (left : Spend.Parses sig)
    (right : Spend.Parses pk) (active : flags.p2sh = true) :
    LoopEnv permissions live (start body i input sig pk) old thread (spot 0) (spot 55)
      (spot 61) := by
  have c := caller (flags := flags) (f := .compare true 0 0) l left right fun _ => active
  exact {
    setup := c.setup
    images := c.engine
    parser := c.parser
    code := c.dispatch
    targets := described l (t := (btcdAMD64ExecuteTargetsBase, btcdAMD64ExecuteTargets))
      (by simp [data, constants])
    held := ⟨placed (fun _ => busy_live) (by decide), placed busy_roots (by decide)⟩
    clear := ⟨apart (by decide) (by decide) (.inr (by decide)),
      apart (by decide) (by decide) (.inr (by decide)),
      apart (by decide) (by decide) (.inr (by decide))⟩
    free := fun a n alive away => (c.free a n alive away).1
    outside := apart (by decide) (by decide) (.inl (by decide))
    frame := {
      read := interval (by decide) fun x lo hi =>
        have low := hi.trans_le (show (dupBase (child old)).toNat + 148 ≤ 2 ^ 47 by decide)
        ⟨low, Nat.le_trans (by decide) lo, low⟩
      write := interval (by decide) fun x lo hi =>
        have low := hi.trans_le (show (dupBase (child old)).toNat + 148 ≤ 2 ^ 47 by decide)
        ⟨low, (show 0x4000000 ≤ (dupBase (child old)).toNat by decide).trans lo, low⟩
      outside := fun a n alive away => live_apart alive away (by decide) (by decide)
      engine := apart (by decide) (by decide) (.inr (by decide))
      array := apart (by decide) (by decide) (.inr (by decide))
      items := interval (by decide) fun x lo hi =>
        have low := hi.trans_le (show (spot 61).toNat + 24 * 1003 ≤ 2 ^ 47 by decide)
        ⟨low, Nat.le_trans (by decide) lo, low⟩ } }

/-- The first memory is still there for the reads of the loop. -/
private theorem board_kept :
    Core.Heap.Preserved live old 296 (start body i input sig pk)
      (board mark body i input sig pk flags) := fun _ _ alive away =>
  Spend.TxRead.Spans.keep (P := Lasting live old) (fun _ h => board_same h)
    ⟨alive.1, fun j lt => ⟨alive.2 j lt, away j lt⟩⟩

/-- What the loop may read is live. -/
theorem around_eq : (fun x => live x ∨ 0x40001b8 ≤ x.toNat ∧ x.toNat < 0x40001e8) =
    Around issued old := by
  funext x
  have small := x.isLt
  have off : (x - (old + 72)).toNat < 224 ↔ 0x7d0000000048 ≤ x.toNat ∧
      x.toNat < 0x7d0000000128 := by
    rw [BitVec.toNat_sub, show (old + 72).toNat = 0x7d0000000048 from by decide]
    omega
  refine propext ?_
  unfold Around issued live
  rw [off]
  have far (high : 0x79fffffffff8 ≤ x.toNat) : ¬arena.Record x := fun mine => by
    have := records mine
    omega
  tauto

/-- A script in the lower memory is an input of the parser at the entry of
Execute. -/
theorem board_input {bytes : List UInt8} (l : Fits body i input sig pk)
    (low : Low a bytes.length) (small : bytes.length ≤ 10000) (parses : Spend.Parses bytes)
    (contents : ∀ j (hj : j < bytes.length),
      start body i input sig pk (a + word j) = bytes[j].toBitVec) :
    ParseInput permissions (Around issued old) (board mark body i input sig pk flags) old thread a
      (word bytes.length) bytes := by
  have h := parse_input l low small parses contents
  exact { h with
    backing := low.live.mono fun x alive => around_eq ▸ .inl alive
    contents := fun j lt => (board_same (low.held.2 j lt).2).trans (contents j lt) }

/-- The loop at the entry of Execute. -/
theorem board_env (l : Fits body i input sig pk) (left : Spend.Parses sig)
    (right : Spend.Parses pk) (active : flags.p2sh = true) :
    LoopEnv permissions (Around issued old) (board mark body i input sig pk flags) old thread
      (spot 0) (spot 55) (spot 61) := by
  have c := caller (flags := flags) (f := .compare true 0 0) l left right fun _ => active
  rw [← around_eq]
  refine (first_env l left right active).rebase board_kept (fun x mine => ?_) c.locking
  have one {b : Word} {n : Nat} (far : 0x40001e8 ≤ b.toNat ∨ b.toNat + n ≤ 0x40001b8)
      (fits : b.toNat + n ≤ 2 ^ 64) : DisjointRead b n x 1 :=
    apart fits (by omega) (by omega)
  exact ⟨⟨one (by decide) (by decide), one (by decide) (by decide), one (by decide) (by decide)⟩,
    one (by decide) (by decide), one (by decide) (by decide), one (by decide) (by decide)⟩

private theorem base_nat : (Execute.base old).toNat = 0x7cffffffff98 := by decide

private theorem area_nat (small : depth ≤ 2 ^ 40) :
    (Execute.base old - word depth).toNat = 0x7cffffffff98 - depth := by
  rw [BitVec.toNat_sub, base_nat, word, BitVec.toNat_ofNat]
  omega

/-- What the runtime leaves alone during Execute. -/
private theorem kept_safe (used : arena.used m = 6070) (free : ¬arena.Record x)
    (place : (x.toNat < 0x4000000 + 8 * 6070 ∨ 0x79fffffffff8 ≤ x.toNat ∧
      x.toNat < 0x7a0000000000) ∨ 0x7cffffffff98 ≤ x.toNat) :
    arena.heap.Safe (Execute.base old) m x := by
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  change x.toNat < 0x7a0000000000 ∨ (Execute.base old).toNat ≤ x.toNat
  rw [base_nat]
  omega

/-- An address outside the stack area. -/
private theorem area_off (small : depth ≤ 2 ^ 40) (low : x.toNat < 0x7a0000000000) :
    (loopArea old depth).Off x := by
  change depth + 400 ≤ (x - (Execute.base old - word depth)).toNat
  rw [BitVec.toNat_sub, area_nat small]
  omega

set_option maxRecDepth 2048 in
/-- The stack area of the loop is available. -/
private theorem loop_held (small : depth ≤ 2 ^ 40) :
    StackArea.Held permissions arena.heap (loopArea old depth) := by
  have at_ := area_nat small
  refine ⟨?_, interval ?_ fun x lo hi => ?_, interval ?_ fun x lo hi => ?_, fun x mine => ?_⟩
  · change 0x7a0000000000 + depth ≤ (Execute.base old).toNat
    rw [base_nat]
    omega
  · change (Execute.base old - word depth).toNat + (depth + 400) ≤ _
    omega
  · change (Execute.base old - word depth).toNat ≤ _ at lo
    change _ < (Execute.base old - word depth).toNat + (depth + 400) at hi
    rw [at_] at lo hi
    exact ⟨by omega, by omega⟩
  · change (Execute.base old - word depth).toNat + (depth + 400) ≤ _
    omega
  · change (Execute.base old - word depth).toNat ≤ _ at lo
    change _ < (Execute.base old - word depth).toNat + (depth + 400) at hi
    rw [at_] at lo hi
    change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
    omega
  have := records mine
  exact area_off small (by omega)

/-- An input of Execute lies below the free part of the arena or in the stack bound. -/
theorem issued_low (h : issued x) : x.toNat < 0x4000000 + 8 * 6070 ∨
    0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000 := by
  unfold issued at h
  omega

/-- The stack area of Execute, with the inputs of any of the two memories. -/
theorem board_frame {I : Word → Prop} {first : Memory} (used : arena.used m = 6070)
    (small : depth ≤ 2 ^ 40) (sub : ∀ x, I x → issued x) (same : ∀ x, I x → m x = first x)
    (guard : Span I (thread + 16) 8) (bound : readLE first (thread + 16) 8 = stackLimit) :
    GoFrame permissions arena.heap (loopArea old depth) thread I first m where
  held := loop_held small
  aligned := (by decide : (Execute.base old).toNat % 8 = 0)
  used := by
    refine ⟨interval (show (Execute.base old).toNat + 400 ≤ 2 ^ 64 by decide) fun x lo hi =>
      kept_safe used (fun mine => ?_) (.inr (base_nat ▸ lo)), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0x7cffffffff98 ≤ x.toNat := base_nat ▸ lo
      omega
    change 0x7a0000000000 ≤ x.toNat at lo
    change 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat
    omega
  guard := ⟨by decide, guard_read.mono fun _ h => h.2, guard⟩
  bound := by
    rw [bound]
    change 0x7a0000001000 + depth ≤ (Execute.base old).toNat
    rw [base_nat]
    omega
  mark _ := by
    rw [bound]
    exact guard_mark
  off x mem := area_off small (by have := issued_low (sub x mem); omega)
  same := same
  safe x mem := kept_safe used (issued_free (sub x mem)) (.inl (issued_low (sub x mem)))

/-- An object of the engine that holds no input. -/
theorem board_owned (used : arena.used m = 6070) (small : depth ≤ 2 ^ 40)
    (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x4000000 + 8 * 6070)
    (free : a.toNat + n ≤ 0x40001b8 ∨ 0x40001e8 ≤ a.toNat) :
    GoOwned permissions arena.heap (loopArea old depth) issued a n m where
  read := interval (by omega) fun x lo up =>
    show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega
  write := interval (by omega) fun x down up =>
    ⟨show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩
  safe := interval (by omega) fun x down up => kept_safe used (fun mine => by
    have := records mine
    omega) (.inl (.inl (by omega)))
  off := interval (by omega) fun x _ up => area_off small (by omega)
  apart x mine := by
    unfold issued at mine
    rw [BitVec.toNat_sub]
    omega

/-- The premises of the loop at the entry of Execute. -/
theorem board_world (l : Fits body i input sig pk) (left : Spend.Parses sig)
    (right : Spend.Parses pk) (active : flags.p2sh = true) (deep : 400 ≤ depth)
    (small : depth ≤ 2 ^ 40) :
    World permissions arena.heap issued (board mark body i input sig pk flags) old thread (spot 0)
      (spot 55) (spot 61) depth where
  env := board_env l left right active
  frame := board_frame board_used small (fun _ h => h) (fun _ _ => rfl)
    (guard_held.mono fun _ => issued_lasting)
    ((Spend.TxRead.Spans.keep (fun _ h => board_same h) guard_held).trans start_guard)
  deep := deep
  engine := board_owned board_used small (by decide) (by decide) (by decide)
  items := board_owned board_used small (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Model
