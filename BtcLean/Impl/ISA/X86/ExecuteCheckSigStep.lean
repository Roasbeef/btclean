import BtcLean.Impl.ISA.X86.ExecuteCheckSigCall

/-!
  # The x86-64 CHECKSIG entry

  Checked claims:
  * The indexed jump and direct call reach the linked handler.
  * The input slices and all prior headers survive the charge and
    the dispatcher frame.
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

/-- The live opcode selects the handler after a checked read, charge and jump. -/
def CheckSigPath (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm main bp ra g data index : Word) (bytes : List UInt8)
    (pos cap d count : Nat) (ordinal : Word) (t v : State) : Prop :=
  ∃ u w, ReadOpcode p t (child old) vm data bytes pos cap ⟨172, []⟩
      (bytes.drop (pos + 1)) ordinal (word count) u ∧
    CheckedTrace p u w ∧
    AtCounted live m old fs vm main bp ra g data index bytes pos cap d count ordinal 172 t u w ∧
    CheckedTrace p w v ∧ HandlerEntry live m old fs vm main g d 172 btcdAMD64OpcodeCheckSigBase
      (btcdAMD64DispatchOpcodeBase + 2543) t w v

/-- At a live OP_CHECKSIG, Step reaches the linked routine
with the original stack and the exact dispatcher link. -/
theorem PushReady.checkSig {sigLen : Word}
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
    (deep : DupFrame p live old vm main 1003)
    (op : bytes[pos]'ready.remaining.1 = 172) :
    Spend.Parses (bytes.drop (pos + 1)) ∧
    ∃ v, CheckSigPath p live m old fs vm main (r 5) ra (r 14) (r 0) index bytes
      pos capacity.toNat d count ordinal t v := by
  obtain ⟨tail, u, path, _, w, run, jump⟩ := ready.enterCounted h env images image ctx
    code free clear outside bound charge depth op (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, v, trace, entry⟩ := jump.enterHandler (dest := btcdAMD64OpcodeCheckSigBase)
    (linkPC := btcdAMD64DispatchOpcodeBase + 2543) code deep depth checkSigTarget
    (by intro m r f fs sp; exact callCheckSig (r := r) (f := f) (fs := fs))
  exact ⟨tail, v, u, w, path, run, jump, trace, entry⟩

end BtcLean.Impl.ISA.X86.Execute
