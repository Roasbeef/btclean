import BtcLean.Impl.ISA.X86.EngineWitnessFlagEncoding

/-!
  # Shared x86-64 encoding return frame

  The DER error path only needs the original call, its link and spills,
  the active guard and the preserved executable images. These facts
  remain meaningful for every key length.

  Checked claims:
  * The ordinary encoding request supplies the shared return frame.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (old live window separate)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

/-- The call and live state consumed when the DER checker returns
through its parser, verifier and CHECKSIG caller. -/
structure EncodingReturnFrame (m : Memory) (t u : State) (method : UInt8) : Prop where
  /-- The parser makes the linked encoding call. -/
  call : EncodingCall permissions valueFrame t u
  /-- The stack link points back to the actual parser. -/
  link : readLE u.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269
  /-- The parser keeps the method word and all argument spills in its frame. -/
  state : EncodingState t u method
  /-- The original thread guard remains available. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- All protected live caller regions remain unchanged. -/
  kept : Core.Heap.Preserved live old 296 m u.mem
  /-- Every linked method remains available in executable memory. -/
  code : ∀ {base : Word} {bytes : Array (BitVec 8)} (j : Nat),
    verifierImages[j]? = some (.image base bytes) →
    Loaded live old u.mem base bytes (UserSpan permissions.executable base bytes.size)

/-- The original encoding call provides all the state needed on the
DER return, without inspecting the parser's key argument. -/
theorem EncodingRequest.returnFrame {m : Memory} {flags : Script.Flags} {i : Nat}
    {signature key : Script.Token} {t u : State} {method : UInt8}
    (entry : EncodingRequest m flags i signature key t u method) :
    EncodingReturnFrame m t u method :=
  ⟨entry.call, entry.link, entry.state, entry.guard, entry.kept, entry.code⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
