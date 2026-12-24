import BtcLean.Impl.ISA.Core.StackItemsEmptyTop
import BtcLean.Impl.ISA.X86.EvalZeroKeyPushed
import BtcLean.Impl.ISA.X86.EvalBothZeroRead

/-!
  # Two occupied null slots in the linked x86-64 unlocking interpreter

  Both opcodes can use any complete encoding of zero. The first
  insertion allocates 24 bytes, the second replaces that array with
  48 bytes and neither insertion allocates a payload.

  Checked claims:
  * The actual interpreter return publishes two null headers in order.
  * The combined result separates null storage from a signature payload.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackItems (Items withItems withRegion)
open Sequence
open Verify.SequencePool (permissions live respond Supply lower access move give)
open Core.SequencePool (Earlier reader headers payload)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {m : Memory} {f : Flags} {r : Nat → Word} {err canary ret data stop stack array : Word}
  {op firstOp : UInt8} {program bytes : List UInt8} {signature : Script.Token} {cap : Nat}
  {items : Items} {s t : State}

/-- Two array allocations and one array release are the only runtime
calls of the path through two empty pushes. -/
def BothZeroPath (stack : Word) (s back : State) : Prop :=
  let base := coreAMD64EvalScriptBase
  ∃ first read,
    Eval.Copy.Via permissions live reserve (base + 1094) low (headers 1) s first ∧
    first.pc = base + 723 ∧ CheckedTrace permissions first read ∧ read.pc = base + 533 ∧
    NullVia permissions live reserveKey 0 sp low 0x6000 stack (headers 1) (headers 2) 1
      read back ∧ back.pc = base + 723

/-- Two empty pushes return successfully with two occupied null
headers and no payload or reader allocation. -/
theorem returns_bothZero
    (prog : Program permissions m coreAMD64EvalScriptBase sp 0x6000 err canary ret
      r data stop program)
    (env : Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000 err
      canary data program.length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32) (off : (r 2).truncate 32 &&& 64 = 0)
    (init : Supply m 0) (seq : Spend.ZeroKeyPush program ⟨firstOp, []⟩ op) :
    ∃ back, BothZeroPath (r 7) ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩ back ∧
      Supply back.mem 2 ∧
      Returns permissions back (Published permissions live r sp low 0x6000 err ret
        (headers 2) 2 [(0, []), (0, [])] m) := by
  have small := seq.length.trans (by decide : 530 ≤ 10000)
  obtain ⟨tail, rest, rfl, bound, _, parse, push, last⟩ := seq
  dsimp only at bound parse
  have whole : Suffix data (firstOp :: tail) data (firstOp :: tail) :=
    ⟨0, (BitVec.add_zero _).symm, Nat.zero_add _, rfl⟩
  have remaining := whole.drop parse
  obtain ⟨array, first, called, ready, exit⟩ :=
    beginZeroPush (f := f) prog env empty apart small off bound parse (initialArray _)
  obtain ⟨rfl, one⟩ :=
    firstAddress (s := ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩) (t := first) init called
  obtain ⟨_, view, _⟩ := remaining.ready ready.frame prog env object
  obtain ⟨loop, advance, point⟩ := ready.advance env prog view.live
  obtain ⟨read, trace, state⟩ := point.readNull prog env object remaining last
  have work := state.frame.inputs prog env (offset := 0) (k := 0) (Nat.zero_le _)
  rw [show data + word 0 = data from BitVec.add_zero _] at work
  have service := keyService (items := [(0, [])]) rfl earlierZero (cap := 0) (by decide) read
  obtain ⟨array, back, grow, done⟩ :=
    state.grow (bias := 0) prog work push (by simp) service
  have path := (one.path advance).path trace
  obtain ⟨rfl, two⟩ := keyAddress path grow
  have same : inserting live 0 0 [(0, [])] = live := by
    rw [inserting, withNullBuffer, withZero]
  rw [same] at grow
  exact ⟨back, ⟨first, read, called, ready.pc, advance.trans trace, state.pc, grow, done.pc⟩,
    two, done.returns env prog.ready.text exit (by simp)⟩

/-- A nonempty signature owns its payload and an empty one owns
only its null header. The key always occupies the second slot. -/
abbrev zeroKeyItems (bytes : List UInt8) : Items := StackItems.emptyTop (payload 0) bytes

/-- Whether a reader must be deleted depends on the signature alone. -/
def WithZeroKey (bytes : List UInt8) (stack : Word) (s back : State) : Prop :=
  if bytes = [] then BothZeroPath stack s back else ZeroKeyPath bytes stack s back

/-- Every represented pair ending in an empty key reaches success
with the corresponding two slots and the caller's registers restored. -/
theorem returns_withZeroKey {site : Word}
    (prog : Program permissions m coreAMD64EvalScriptBase sp 0x6000 err canary ret
      r data stop program)
    (env : Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000 err
      canary data program.length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32) (off : (r 2).truncate 32 &&& 64 = 0)
    (init : Supply m 0) (area : r 9 = sp + site) (status : site = 2176 ∨ site = 2304)
    (err' : err = 0x4000) (seq : Spend.ZeroKeyPush program signature op) :
    ∃ back, WithZeroKey signature.data (r 7) ⟨coreAMD64EvalScriptBase, r, f, m, 0x6000⟩ back ∧
      Supply back.mem 2 ∧
      Returns permissions back (Published permissions live r sp low 0x6000 err ret
        (headers 2) 2 (zeroKeyItems signature.data) m) := by
  obtain ⟨firstOp, bytes⟩ := signature
  cases bytes with
  | nil => exact returns_bothZero prog env empty apart object off init seq
  | cons head tail =>
    exact returns_zeroKey prog env empty apart object off init area status err' seq
      (List.length_pos_of_ne_nil (List.cons_ne_nil _ _))

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
