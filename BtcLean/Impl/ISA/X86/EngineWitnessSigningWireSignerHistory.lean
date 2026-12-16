import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerFrame

/-!
  # The x86-64 signing caller across SHA and serialization

  Checked claims:
  * The measured hash driver and its nested services preserve all earlier signing slots.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The earlier caller survives an update below its saved BP and
outside the region occupied by earlier fixture objects. -/
theorem SignerFrame.after (frame : SignerFrame u x)
    (kept : Core.Heap.Preserved live old 296 x.mem y.mem)
    (fs : y.fsBase = x.fsBase)
    (above : ∀ (a : Word) (n : Nat), (signingSP + 240).toNat ≤ a.toNat →
      a.toNat + n ≤ patternPtr.toNat → readLE y.mem a n = readLE x.mem a n) :
    SignerFrame u y :=
  ⟨fun a n lo hi => (above a n (le_trans (by decide) lo) hi).trans (frame.upper a n lo hi),
    frame.kept.trans kept, fs.trans frame.fs,
    (above _ _ le_rfl (by decide)).trans frame.base,
    (above _ _ (by decide) (by decide)).trans frame.link⟩

/-- The exact driver footprint lies outside the saved signing slots. -/
theorem SignerFrame.during (frame : SignerFrame u x) (held : HashFrame x.mem y.mem n)
    (fit : hashPtr.toNat + n ≤ 2 ^ 64) (fs : y.fsBase = x.fsBase) : SignerFrame u y :=
  frame.after (held.kept fit) fs fun _ _ lo hi =>
    held.read fit (le_trans (by decide) lo) (le_trans hi (by decide))

/-- Both nested SHA calls push their links in the same low driver slot. -/
theorem SignerFrame.push (frame : SignerFrame u x)
    (held : Framed x.mem y.mem driverSP 8) (fs : y.fsBase = x.fsBase) : SignerFrame u y :=
  frame.after (fun _ _ seen safe => held _ _ (outside (by decide) (by decide) seen safe)) fs
    fun _ _ lo hi => held _ _
      (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))

/-- Sum writes only its arguments, scratch and newly granted slice. -/
theorem WireSumGrant.signer (grant : WireSumGrant p scratch prior s t)
    (frame : SignerFrame u s) : SignerFrame u t := by
  apply frame.after grant.kept grant.fs
  intro a n lo hi
  exact grant.read
    (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inr (hi.trans (by decide))))

/-- The second digest, both checked transfers and the driver RET
preserve all earlier code, the signer and the original engine. -/
theorem DriverReturned.signer (state : DriverReturned v t)
    (grant : SecondGrant p scratch prior s v) (frame : SignerFrame u s) : SignerFrame u t := by
  have keep : Core.Heap.Preserved live old 296 s.mem t.mem := by
    rw [state.mem]
    exact grant.kept.trans (delivered_kept _)
  apply frame.after keep (state.fs.trans grant.fs)
  intro a n lo hi
  rw [state.mem]
  have apart : ∀ {base : Word} {k : Nat}, base.toNat + k ≤ (signingSP + 240).toNat →
      DisjointRead base k a n :=
    fun room => separate (le_trans room (by decide)) (hi.trans (by decide)) (.inl (room.trans lo))
  exact (delivered_read (apart (by decide)) (apart (by decide))).trans
    (grant.read (apart (by decide)) (apart (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
