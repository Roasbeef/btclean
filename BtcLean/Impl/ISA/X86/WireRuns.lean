import BtcLean.Impl.ISA.X86.WireCalls

/-!
  # What the BIP143 hash needs from its two writers on x86-64

  The BIP143 serializer calls WriteVarBytes and WriteTxOut for a SHA-256
  digest. This module states what a caller needs to know about both calls, in
  every frame whose inputs contain the linked code. The library may serve the
  calls, or their machine code may run.

  Checked claims:
  * A library that serves both calls gives these facts.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
    GoEnter p H depth 56 btcdAMD64WriteVarBytesBase btcdAMD64WriteVarBytes I start s →
    writerAssert.Table p H s.mem (s.regs 0) →
    GoSink p H ⟨s.regs 4, depth, 56⟩ I (s.regs 3) msg s.mem →
    msg.length + input.length < 2 ^ 60 → s.regs 1 = 0 →
    s.regs 6 = word input.length →
    input.length ≤ (s.regs 8).toNat ∧ (s.regs 8).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 7) input.length →
    Clear [(s.regs 3, 120)] (s.regs 7) input.length →
    ShaReply.argument s.mem (s.regs 7) (s.regs 6) = input →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      ShaStream.At t.mem (s.regs 3) (msg ++ Script.Sighash.serializeScriptCode input) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 120), (s.regs 4 + 8, 48)] fee s.mem
        t.mem) s
  /-- WriteTxOut appends the serialization of one output. Its error is nil. -/
  output : ∀ (I : Word → Prop) (start : Memory) (msg : List UInt8) (s : State),
    (∀ x, K x → I x) → (∀ x, K x → start x = first x) →
    GoEnter p H depth 40 btcdAMD64WriteTxOutBase btcdAMD64WriteTxOut I start s →
    writerAssert.Table p H s.mem (s.regs 0) →
    GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 3) msg s.mem →
    msg.length + (TxRead.slice s.mem (s.regs 6 + 8)).length < 2 ^ 60 →
    s.regs 1 = 0 → s.regs 7 = 0 → (s.regs 6).toNat % 8 = 0 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 6) 32 →
    Clear [(s.regs 3, 120)] (s.regs 6) 32 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (readLE s.mem (s.regs 6 + 8) 8)
      (TxRead.count s.mem (s.regs 6 + 8)) →
    Clear [(s.regs 3, 120)] (readLE s.mem (s.regs 6 + 8) 8)
      (TxRead.count s.mem (s.regs 6 + 8)) →
    TxRead.count s.mem (s.regs 6 + 8) ≤ (readLE s.mem (s.regs 6 + 24) 8).toNat ∧
      (readLE s.mem (s.regs 6 + 24) 8).toNat < 2 ^ 63 →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      ShaStream.At t.mem (s.regs 3) (msg ++ Codec.encode (TxRead.output s.mem (s.regs 6))) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 3, 120), (s.regs 4 + 8, 32)] fee s.mem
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

end BtcLean.Impl.ISA.X86
