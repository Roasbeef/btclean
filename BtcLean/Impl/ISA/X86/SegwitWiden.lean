import BtcLean.Impl.ISA.X86.SegwitHashes
import BtcLean.Impl.ISA.X86.SegwitNested

/-!
  # The BIP143 inputs in a later memory on x86-64

  calcWitnessSignatureHashRaw writes the closure to its frame and calls
  DoubleHashRaw. For that call the current memory is the reference, and the
  closure is one more input.

  Checked claims:
  * The transaction, the cached hashes and the script code still have their
    first contents.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {g : Word} {depth e fee i : Nat}
  {I J : Word → Prop} {start m : Memory} {v : Args} {raw : List UInt8} {A : StackArea}

private theorem count_kept (frame : GoFrame p H A g I start m) {b : Word}
    (span : Span (fun x => p.readable x ∧ I x) (b + 8) 8) :
    TxRead.count m b = TxRead.count start b :=
  congrArg BitVec.toNat (frame.read (span.mono fun _ h => h.2))

/-- The transaction still decodes to the same body. -/
theorem Env.body (env : Env p lib H depth I start e fee v raw i)
    (frame : GoFrame p H A g I start m) :
    TxRead.body m v.tx = TxRead.body start v.tx := env.tx.body fun x mem => frame.same x mem.2

/-- The cached hashes still belong to the transaction. -/
theorem Env.hashed (env : Env p lib H depth I start e fee v raw i)
    (frame : GoFrame p H A g I start m) (hashed : Hashed start v) : Hashed m v := by
  have keep (off : Nat) (fits : off + 32 ≤ 96) :
      ShaReply.argument m (v.hashes + word off) 32 =
        ShaReply.argument start (v.hashes + word off) 32 :=
    frame.argument (env.hashes.2.field off 32 fits)
  have zero : v.hashes + word 0 = v.hashes := BitVec.add_zero _
  have first := keep 0 (by decide)
  rw [zero] at first
  unfold Hashed
  rw [env.body frame, first, show ShaReply.argument m (v.hashes + 32) 32 = _ from
    keep 32 (by decide),
    show ShaReply.argument m (v.hashes + 64) 32 = _ from keep 64 (by decide)]
  exact hashed

/-- The environment for a callee with more inputs. -/
theorem Env.widen (env : Env p lib H depth I start e fee v raw i)
    (frame : GoFrame p H A g I start m) :
    Env p lib H depth (fun x => I x ∨ J x) m e fee v raw i := by
  have same : ∀ x, (p.readable x ∧ I x) → m x = start x := fun x mem => frame.same x mem.2
  have header (off : Nat) (fits : off + 8 ≤ 64) := env.tx.header.field off 8 fits
  have countIn : TxRead.count m (v.tx + 8) = TxRead.count start (v.tx + 8) :=
    count_kept frame (by rw [BitVec.add_assoc]; exact header 16 (by decide))
  have countOut : TxRead.count m (v.tx + 32) = TxRead.count start (v.tx + 32) :=
    count_kept frame (by rw [BitVec.add_assoc]; exact header 40 (by decide))
  have rowOut {j : Nat} (lt : j < TxRead.count start (v.tx + 32)) :
      TxRead.entry m (v.tx + 32) j = TxRead.entry start (v.tx + 32) j := by
    rw [TxRead.entry, TxRead.entry, show readLE m (v.tx + 32) 8 = _ from
      frame.read ((header 32 (by decide)).mono fun _ h => h.2)]
    exact frame.read ((env.tx.outs.field (8 * j) 8 (by omega)).mono fun _ h => h.2)
  exact {
    code := env.code.widen frame
    user := env.user
    object := env.object.widen frame
    append := env.append.widen frame
    varBytes := env.varBytes.widen frame
    types := fun k => (env.types k).widenX86 frame
    makes := env.makes
    sha := env.sha
    wire := env.wire.widen (fun _ => .inl) fun x mem => frame.same x mem
    nested := env.nested
    driver := fun t mem => (env.driver t mem).widen frame
    tables := fun t mem => (env.tables t mem).widenX86 frame
    output := fun t mem => (env.output t mem).widen frame
    tx := RV64.Legacy.spans_mono (fun _ h => ⟨h.1, .inl h.2⟩) (env.tx.kept same)
    short := fun j lt => by
      rw [countOut] at lt
      rw [rowOut lt, count_kept frame (by
        rw [BitVec.add_assoc]
        exact (env.tx.output j lt).field 16 8 (by decide))]
      exact env.short j lt
    full := env.full.kept same env.tx
    lined := RV64.Legacy.aligned_after same env.tx env.lined
    index := ⟨env.index.1, by rw [countIn]; exact env.index.2⟩
    hashes := ⟨env.hashes.1, env.hashes.2.mono fun _ => .inl⟩
    script := ⟨env.script.1, env.script.2.mono fun _ => .inl⟩
    size := env.size
    bytes := (frame.argument (by
      have fits : (word raw.length).toNat = raw.length :=
        Nat.mod_eq_of_lt (by have := env.size.2.2.2; omega)
      rw [fits]
      exact env.script.2)).trans env.bytes }

end BtcLean.Impl.ISA.X86.Segwit
