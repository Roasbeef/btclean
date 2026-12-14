import BtcLean.Impl.ISA.X86.ExecuteCountedEntry
import BtcLean.Impl.ISA.X86.ExecuteEnabledTable

/-!
  # The x86-64 EQUALVERIFY dispatch

  Checked claims:
  * The instruction at the current cursor supplies opcode 136.
  * The linked opcode test reads the protected switch entry before
    charging the operation and entering the main dispatcher.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

/-- Step consumes OP_EQUALVERIFY, takes its enabled switch entry,
charges one operation and reaches its indexed dispatch branch. -/
theorem PushReady.enterEqualVerify {sigLen : Word}
    (ready : PushReady live m old fs vm main (r 5) ra (r 14) (r 0) index bytes pos capacity.toNat
      d ordinal (word count) t)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000) (charge : count < 201) (depth : d ≤ 1000)
    (op : bytes[pos]'ready.remaining.1 = 136)
    (table : Loaded live old m btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets
      (UserSpan p.readable btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size)) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ u, ReadOpcode p t (child old) vm (r 0) bytes pos capacity.toNat ⟨136, []⟩
        (bytes.drop (pos + 1)) ordinal (word count) u ∧
      CheckedArrives p u (AtCounted live m old fs vm main (r 5) ra (r 14) (r 0) index bytes
        pos capacity.toNat d count ordinal 136 t u) := by
  apply ready.enterCountedUsing h env images image ctx code free clear outside bound charge
    depth op (by decide) (by decide) (by decide)
  intro out kept
  exact enabledEqualVerify (table.after kept).1 table.2.1

end BtcLean.Impl.ISA.X86.Execute
