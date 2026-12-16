import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagReady
import BtcLean.Impl.ISA.RV64.ExecuteWireTagPut

/-!
  # The RV64 fast encoder caller slots

  Checked claims:
  * The binary writer keeps both caller links, the saved size and the returned pointer.
  * A bounded callee write preserves them when it protects the single link gap.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The fast encoder takes 184 bytes below the current binary writer. -/
def fastSP : Word := tagSP - 184

/-- The enclosing binary writer can resume with the same links and all
the data needed to transmit the new method bytes. -/
structure TagHeld (baseMem : Memory) (method : UInt8) (prior : List UInt8) (m : Memory) : Prop where
  /-- The original digest and writer remain live. -/
  ready : WireWriter m prior
  /-- The upper caller links remain available. -/
  support : WriterSupport baseMem m
  /-- The original interfaces and links are retained. -/
  slots : TagSlots method m
  /-- The new buffer is allocated. -/
  fresh : Allocated permissions (bufferLive tagSP tagPtr) tagSP tagPtr 4
  /-- The binary writer can reload its saved size. -/
  count : readLE m (tagSP + 88) 8 = 4
  /-- The binary writer now holds the actual allocated pointer. -/
  ptr : readLE m (tagSP + 200) 8 = tagPtr

/-- All slots above the frame are disjoint from a bounded write.
The nested callee also preserves the link in the gap. -/
theorem TagHeld.stack (held : TagHeld baseMem method prior m) (frame : Framed m heap sp n)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + n ≤ (tagSP + 88).toNat)
    (saved : readLE heap (tagSP + 0) 8 = readLE m
    (tagSP + 0) 8) : TagHeld baseMem method prior heap := by
  have keep {a : Word} {k : Nat} (after : (tagSP + 88).toNat ≤ a.toNat)
      (endp : a.toNat + k ≤ 2 ^ 64) : readLE heap a k = readLE m a k :=
    frame _ _ (separate (hi.trans (by decide)) endp (.inl (hi.trans after)))
  refine ⟨held.ready.caller frame lo (hi.trans (by decide)),
    held.support.stack frame lo (hi.trans (by decide)), ?_, held.fresh, ?_, ?_⟩
  · unfold TagSlots
    simp (disch := decide) only [keep, saved]
    exact held.slots
  · rw [keep (by decide) (by decide), held.count]
  rw [keep (by decide) (by decide), held.ptr]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
