import BtcLean.Impl.ISA.LeafGiven
import BtcLean.Impl.ISA.LoopGiven
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.TapscriptCalls

/-!
  # What the signature opcodes of a tapscript need on RV64

  The four signature opcodes read the transaction and the record of the script
  path, and they call the BIP340 package, SHA-256 and the Go runtime. The proofs
  of the opcodes take one record of premises for all states of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Taproot (CallTools checkCost signCost)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The premises of the signature opcodes for one leaf script. The signature
check may use `depth` bytes of stack below the frame of an opcode, and a call of
the runtime or of a package may use `e` bytes. The services accept lengths up to
`most` and take at most `fee` from the heap. -/
structure TapscriptNeeds (j : Job) (lib : Library) (spend : SpendContext)
    (annex : Option (List UInt8)) (leaf : Hash256) (depth e fee most : Nat) : Prop where
  /-- The script is a tapscript. -/
  version : j.ctx.sigVersion = .tapscript
  /-- The Script rule checks signatures for the spending transaction and this
  leaf. -/
  checker : j.ctx.checker = spend.signatureChecker annex (some leaf)
  /-- The two functions that the loop shares with older scripts. -/
  texts : ∀ I m, j.extra I m →
    Linked j.p I m (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∧
      Linked j.p I m (btcdRV64OpCheckMultiSigBase, btcdRV64OpCheckMultiSig)
  /-- The memory holds the transaction, the annex and the leaf hash. -/
  leaf : ∀ I m, j.extra I m → LeafGiven j.p I m j.pl.vm j.pl.tap spend annex leaf most
  /-- The code and the services of the signature check. -/
  calls : ∀ I m, j.extra I m → CallTools j.p lib j.H (depth - 480) I m e fee most
  /-- The BIP340 check allows the signature cache of the engine. -/
  cache : ∀ I m, j.extra I m →
    SigCache.TapCache j.p lib j.H e most fee (Seen j.p I) m (readLE m (j.pl.vm + 88) 8)
  /-- Address zero cannot be read. -/
  null : ¬j.p.readable 0
  /-- The runtime keeps its cache of type assertions valid. The heap counts the
  cache among its records, so this is a property of a heap with room. -/
  cached : ∀ m, j.H.charge 24 ≤ j.H.room m → writerAssert.Cached j.p j.H m
  /-- The stack covers the frames of the opcodes and all callees. -/
  deep : 8 ≤ e ∧ e + 568 ≤ depth ∧ 1056 + depth ≤ j.need
  /-- The heap for an opcode with an empty signature: the pops, an error and the push. -/
  empty : j.H.charge 24 + j.H.charge 1 ≤ j.fee ∧ 2 * j.H.charge 24 + j.H.charge 9 ≤ j.fee
  /-- The heap for an opcode with a signature: the pops, the signature check and the push. The
  reserve for the check pays a part of it. -/
  price : ∀ ext, checkCost j.H fee ext annex + j.H.charge 1 ≤ j.fee + j.sign ∧
    j.H.charge 24 + checkCost j.H fee ext annex + j.H.charge 9 ≤ j.fee + j.sign

/-- The fee and the reserve for a check pay for both opcodes. Without a signature the fee pays. -/
theorem TapscriptNeeds.pays {j : Job} {lib : Library} {spend : SpendContext}
    {annex : Option (List UInt8)} {leaf : Hash256} {depth e fee most : Nat}
    (M : TapscriptNeeds j lib spend annex leaf depth e fee most) (ext : ScriptPathExtension)
    (sig : List UInt8) :
    signCost j.H fee ext annex sig + j.H.charge 1 ≤
        j.fee + (if sig = [] then 0 else j.signing) ∧
      j.H.charge 24 + signCost j.H fee ext annex sig + j.H.charge 9 ≤
        j.fee + (if sig = [] then 0 else j.signing) := by
  unfold signCost
  split
  · have := M.empty
    omega
  · rw [Job.signing, ite_eq_left M.version]
    exact M.price ext

end BtcLean.Impl.ISA.RV64.Loop
