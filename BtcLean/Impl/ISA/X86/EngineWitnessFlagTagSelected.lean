import BtcLean.Impl.ISA.X86.EngineWitnessFlagTag

/-!
  # The x86-64 method word write

  The observed encoder exit carries the method byte into the
  checked write at the end of the signing message.

  Checked claims:
  * The selected tag grant reaches the complete legacy preimage.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script
open BtcLean.Serialize
set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The observed encoder exit carries the method byte into the
checked write at the end of the signing message. -/
def TagSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (ptr : Word) (q z v : State) : Prop :=
  ∃ done : BodyReturned tx i hash signature.data method ptr q z,
    let access := hashAccess done.ctx.space.outputs.grant
    let prior := Codec.encode done.ctx.effective
    let link := btcdAMD64BinaryWriteBase + 215
    ∃ s k, X86.CheckedTrace access z s ∧ ReleaseEntry q.mem method prior s ∧
      X86.CheckedTrace access s k ∧ ReleaseRequest q.mem method prior k ∧ k.fsBase = z.fsBase ∧
      ∃ d e f h l m n a, Sent access sample k d ∧ X86.Returns access d (· = e) ∧
        X86.Returns access e (· = f) ∧ EncoderReturned q.mem method prior f ∧
        f.fsBase = k.fsBase ∧ X86.CheckedTrace access f h ∧ TagEntry q.mem method prior h ∧
        h.fsBase = f.fsBase ∧ X86.CheckedTrace access h l ∧ TagSize q.mem method prior l ∧
        X86.CheckedTrace access l m ∧ X86.Returns access m (· = n) ∧
        TagMeasured q.mem method prior n ∧ X86.CheckedTrace access n a ∧
        TagRequest q.mem method prior a ∧ a.fsBase = h.fsBase ∧
        ∃ b c g o p t, TagGrant access sample a b ∧ TagReady q.mem access method prior b ∧
          b.fsBase = a.fsBase ∧ X86.CheckedTrace access b c ∧
          TagMethod q.mem access method prior c ∧
          c.fsBase = b.fsBase ∧ X86.CheckedTrace access c g ∧ X86.Returns access g (· = o) ∧
          X86.Returns access o (· = p) ∧ X86.CheckedTrace access p t ∧
          TagWriter q.mem access method prior t ∧ t.fsBase = c.fsBase ∧
          ShaWriteRequest access link prior (Codec.encode method.toUInt32) t ∧
          ∃ y r, ShaWriteGrant sample link prior (Codec.encode method.toUInt32) t y ∧
            X86.Returns access y (· = r) ∧ X86.Returns access r (· = v) ∧
            MessageReady q.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
              tx.body i method.toUInt32) v ∧ v.fsBase = t.fsBase

/-- The selected tag grant reaches the complete legacy preimage. -/
theorem TagThrough.select (sample : Memory) {ptr : Word} {q z : State}
    {next : State → Prop}
    (run : TagThrough tx i hash signature method ptr q z next) :
    ∃ v, TagSelected sample tx i hash signature method ptr q z v ∧ next v := by
  obtain ⟨done, s, k, h1, h2, h3, h4, h5, more1⟩ := run
  obtain ⟨d, e, f, h, l, m, n, a, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, more2⟩ := more1 sample
  obtain ⟨b, c, g, o, p, t, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34,
    more3⟩ := more2 sample
  obtain ⟨y, r, v, h35, h36, h37, h38, h39, post⟩ := more3 sample
  exact ⟨v, ⟨done, s, k, h1, h2, h3, h4, h5, d, e, f, h, l, m, n, a, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, b, c, g, o, p, t, h22, h23, h24, h25, h26,
    h27, h28, h29, h30, h31, h32, h33, h34, y, r, h35, h36, h37, h38, h39⟩, post⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
