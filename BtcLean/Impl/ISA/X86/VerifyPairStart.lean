import BtcLean.Impl.ISA.X86.VerifyPairEntry

/-!
  # The locking interpreter call for two x86-64 pushes

  The unlocking interpreter leaves an empty main stack and passes
  the original script object to the locking interpreter.

  Checked claims:
  * The linked locking call returns to the verifier with both
    payloads in push order and with the reader released.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

variable {err dest array address cursor : Word} {payload rest : List UInt8}
  {item : Script.Token} {next : UInt8}

/-- At the actual locking call, the interpreter copies both
nonempty payloads to the main stack, releases the reader at its
final capacity and returns to the verifier's Boolean test. -/
theorem startPair
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
    (ctx : Context p m bias sp fs (r 9) canary)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (read : UserSpan p.readable data (op :: tail).length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (copy : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low
      (sp + 1984) fs canary)
    (image : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (suffix : Suffix p live remaining m bias sp low fs r flags items)
    (lib : PushLibrary p live response bias move sp low (r 9) m token.data.length)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s)
    (heap : PairHeap p live response bias move sp low fs (r 9) canary data stop
      (op :: tail).length token item (next :: rest) s) :
    ∃ ptr dest array address t,
      PairPushed p live response bias move sp low fs (r 9)
        ptr dest array address token.data item.data s t := by
  obtain ⟨prog, env, nulls, apart, policy, entry⟩ :=
    (suffix.copyInputs copy image).pushInputs ctx minimal locking span gap read reader path start
  have small := pairLength parse bound readNext limit
  have object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 := by
    rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
    exact ⟨suffix.script.1, suffix.script.2, locking.object.1.storeField 1984 24 (by decide)⟩
  obtain ⟨runtime, alloc, replace, grow, retire, cleanup⟩ := heap
  have result := Eval.Payload.returns_pair (f := s.flags) prog env nulls apart object small policy
    parse pos bound readNext positive limit (by rw [entry]; exact runtime)
    (by rw [entry]; exact alloc) (lib.after path start)
    (by rw [entry]; exact replace) (by rw [entry]; exact grow) retire
    (by rw [entry]; exact cleanup)
  obtain ⟨_, ptr, dest, array, address, w, back, reached, release, last, t, trace, retOp, step,
    done⟩ := result
  rw [entry] at reached
  exact ⟨ptr, dest, array, address, t, ⟨_, _, _, w, back, last, reached, release, trace, retOp,
    step⟩, ownedPair reached pos positive, done⟩

end BtcLean.Impl.ISA.X86.Verify
