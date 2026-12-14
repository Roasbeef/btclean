import BtcLean.Impl.ISA.X86.VerifyPairStart

/-!
  # The x86-64 verifier reaches the two-push truth branch

  The first interpreter sees an empty scriptSig. The second
  interpreter pushes both complete payloads into the same stack.

  Checked claims:
  * From verifier entry, the checked calls and byte scan select
    the branch given by the second payload's Script truth value.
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

/-- With an empty unlocking script and two nonempty data pushes,
the linked verifier executes both interpreters and scans the copied
second payload before making its template or witness checks. -/
theorem pairTest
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
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (off : r 1 &&& 32 = 0) (unlock : EmptyScript p m sp (r 9) (r 7))
    (heap : ∀ s, CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s →
      EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s →
      PairHeap p live response bias move sp low fs (r 9) canary data stop
        (op :: tail).length token item (next :: rest) s) :
    ∃ s t u ptr dest array address,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s ∧
      PairPushed p live response bias move sp low fs (r 9)
        ptr dest array address token.data item.data s t ∧
      CheckedTrace p t u ∧ TopChoice (bias + coreAMD64VerifyScriptBase) sp fs (r 9)
        array (array + 48) t.mem (Script.castToBool item.data) u := by
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  obtain ⟨ptr, dest, array, address, t, run⟩ :=
    startPair parse pos bound readNext positive limit ctx minimal locking span gap read
      reader copy image suffix lib path start (heap s path start.1)
  obtain ⟨mapped, ex, protectedCode⟩ := truthPrefix suffix.text suffix.image
  have loaded := run.mapped copy.write (Eval.preserve path mapped ex) ex
    (protectedCode.mono suffix.subset)
  obtain ⟨_, u, check, choice⟩ := run.test start.1 limit ctx.read ctx.write loaded ex
  exact ⟨s, t, u, ptr, dest, array, address, path, start, run, check, choice⟩

end BtcLean.Impl.ISA.X86.Verify
