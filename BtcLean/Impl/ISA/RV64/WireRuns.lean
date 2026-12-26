import BtcLean.Impl.ISA.RV64.WireCalls

/-!
  # What the BIP143 hash needs from its two writers on RV64

  The BIP143 serializer calls WriteVarBytes and WriteTxOut for a SHA-256
  digest. This module states what a caller needs to know about both calls, in
  every frame whose inputs contain the linked code. The library may serve the
  calls, or their machine code may run.

  Checked claims:
  * A library that serves both calls gives these facts.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- Every run of both writers appends the serialization of its argument to the
digest. The inputs of the caller contain `K` with the values of `first`. -/
structure WireRuns (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (K : Word → Prop) (first : Memory) : Prop where
  /-- WriteVarBytes appends the length and the bytes of a slice. Its error is nil. -/
  script : ∀ (I : Word → Prop) (start : Memory) (msg input : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = first x) →
    GoEnter p H depth 56 btcdRV64WriteVarBytesBase btcdRV64WriteVarBytes I start s →
    writerAssert.Table p H s.mem (s.regs 10) →
    GoSink p H ⟨s.regs 2, depth, 56⟩ I (s.regs 11) msg s.mem →
    msg.length + input.length < 2 ^ 60 → s.regs 12 = 0 →
    s.regs 14 = word input.length → input.length ≤ (s.regs 15).toNat →
    Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 13) input.length →
    Clear [(s.regs 11, 120)] (s.regs 13) input.length →
    ShaReply.argument s.mem (s.regs 13) (s.regs 14) = input →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      ShaStream.At t.mem (s.regs 11) (msg ++ Script.Sighash.serializeScriptCode input) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 120), (s.regs 2 + 8, 48)] fee s.mem
        t.mem) s
  /-- WriteTxOut appends the serialization of one output. Its error is nil. -/
  output : ∀ (I : Word → Prop) (start : Memory) (msg : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = first x) →
    GoEnter p H depth 40 btcdRV64WriteTxOutBase btcdRV64WriteTxOut I start s →
    writerAssert.Table p H s.mem (s.regs 10) →
    GoSink p H ⟨s.regs 2, depth, 40⟩ I (s.regs 11) msg s.mem →
    msg.length + (TxRead.slice s.mem (s.regs 14 + 8)).length < 2 ^ 60 →
    s.regs 12 = 0 → s.regs 13 = 0 → (s.regs 14).toNat % 8 = 0 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 14) 32 →
    Clear [(s.regs 11, 120)] (s.regs 14) 32 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (readLE s.mem (s.regs 14 + 8) 8)
      (TxRead.count s.mem (s.regs 14 + 8)) →
    Clear [(s.regs 11, 120)] (readLE s.mem (s.regs 14 + 8) 8)
      (TxRead.count s.mem (s.regs 14 + 8)) →
    TxRead.count s.mem (s.regs 14 + 8) ≤ (readLE s.mem (s.regs 14 + 24) 8).toNat →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      ShaStream.At t.mem (s.regs 11) (msg ++ Codec.encode (TxRead.output s.mem (s.regs 14))) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 11, 120), (s.regs 2 + 8, 32)] fee s.mem
        t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth fee : Nat} {I K : Word → Prop}
  {first m : Memory}

/-- The facts for a caller with more inputs. -/
theorem WireRuns.widen (h : WireRuns p lib H depth fee K first) (sub : ∀ x, K x → I x)
    (same : ∀ x, K x → m x = first x) : WireRuns p lib H depth fee I m where
  script J start msg input s sub' same' := h.script J start msg input s
    (fun x mem => sub' x (sub x mem)) fun x mem => (same' x (sub x mem)).trans (same x mem)
  output J start msg s sub' same' := h.output J start msg s
    (fun x mem => sub' x (sub x mem)) fun x mem => (same' x (sub x mem)).trans (same x mem)

/-- A library that serves both calls. -/
theorem WireCalls.runs (h : WireCalls p lib H depth fee) : WireRuns p lib H depth fee K first where
  script I start msg input s _ _ enter table sink short pver size cap source clear bytes room :=
    (h.script I start msg input s enter table sink short pver size cap source clear bytes
      room).run fun _ h => .done h
  output I start msg s _ _ enter table sink short pver version even row clear script apart _ room :=
    (h.output I start msg s enter table sink short pver version even row clear script apart
      room).run fun _ h => .done h

end BtcLean.Impl.ISA.RV64
