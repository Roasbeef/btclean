import BtcLean.Impl.ISA.X86.PayToHashParse

/-!
  # A call of checkScriptParses from x86-64 code

  Checked claim: a routine continues after the call for a script that parses. The
  answer is nil, and the frame of the routine is the same.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (parse_run)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g ret text : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State} {script : List UInt8}

/-- The script parses. -/
theorem parses_call (k : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64CheckScriptParsesBase ret sp g m u)
    (parser : Linked p I start (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses))
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next)) (user : Canonical p)
    (tables : Opcodes p I start) (deep : 280 ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (version : u.regs 0 = 0) (args : u.regs 3 = text ∧ u.regs 1 = word script.length)
    (small : script.length < 2 ^ 31)
    (room : script.length ≤ (u.regs 7).toNat ∧ (u.regs 7).toNat < 2 ^ 63)
    (source : Source p H ⟨sp, depth, L.top⟩ m text script.length) (stored : Stored text script m)
    (valid : Spend.Parses script) (avoid : Avoid l [(0, 16)] L.top) (fits : 24 ≤ L.frame) :
    CheckedArrives p u fun t => Runs ret sp g t ∧ t.regs 0 = 0 ∧
      Kept p H L sp g depth I start first l cost t.mem := by
  obtain ⟨rfl, r1⟩ := args
  have inner : 8 + 272 ≤ depth := by omega
  have tall : 40 ≤ 8 + L.top := by unfold Layout.top; omega
  refine arrives_mono (parse_run (at_.enter k.frame parser inner tall canonical) next parser user
    tables le_rfl version r1 small room (k.passes at_ inner tall source)
    (k.bytes at_ (by omega) source stored) valid) fun t ⟨back, nil, effect⟩ => ?_
  exact ⟨at_.back back, nil, k.called at_ (by omega) effect avoid (by omega)⟩

end BtcLean.Impl.ISA.X86
