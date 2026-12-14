import BtcLean.Impl.ISA.X86.ExecuteEqualEntry

/-!
  # The x86-64 EQUALVERIFY caller frame

  Checked claims:
  * All reads outside the tokenizer, count and caller spills are
    preserved to the linked EQUALVERIFY handler.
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

/-- The new read, count and two calls preserve every range clear
of the tokenizer, charge and spill slots. -/
theorem EqualPath.keeps {v : State} {a : Word}
    (run : EqualPath p live m old fs vm main bp ra g data index bytes pos cap d count ordinal t v)
    (stack : DisjointRead (child old) 440 a n)
    (tokenizer : DisjointRead (vm + 176) 88 a n)
    (charge : DisjointRead (vm + 376) 8 a n)
    (link : DisjointRead (dupBase (child old) + 128) 8 a n) :
    readLE v.mem a n = readLE t.mem a n := by
  obtain ⟨u, w, path, _, jump, _, entry⟩ := run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := jump.handler
  change w.mem = nopOutputAt u.mem (child old) vm (count + 1) at mem
  rw [entry.memory, link.read_store, mem]
  exact (nopOutputAt_read _ (fun i hi => le_trans (by decide) (stack i hi)) charge _).trans
    (path.kept stack tokenizer)

end BtcLean.Impl.ISA.X86.Execute
