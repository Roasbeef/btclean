import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSumGrant

/-!
  # The two private regions and the fresh Sum destination

  Checked claims:
  * The SHA spill words occupy exactly the incoming argument area.
  * Outside the two stack intervals and 32-byte result, reads preserve the incoming state.
  * The full returned slice equals the SHA-256 of the established message.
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

/-- Exactly four incoming argument words suffice for the modeled spills. -/
theorem sumSpills_frame (s : State) (m : Memory) :
    Framed m (sumSpills s m) (s.regs 2 + 8) 32 := by
  intro a n gap
  have slot (off : Nat) (fit : off + 8 ≤ 32) :
      DisjointRead (s.regs 2 + word (8 + off)) 8 a n := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact gap.storeField off 8 fit
  dsimp only [sumSpills]
  erw [(slot 24 (by decide)).read_store, (slot 8 (by decide)).read_store,
    (slot 16 (by decide)).read_store, (slot 0 (by decide)).read_store]

/-- All reads outside lower scratch, the four argument words and
the fresh output slice agree with their pre-call values. -/
theorem WireSumGrant.read (grant : WireSumGrant baseMem scratch prior s t) {p : Word} {k : Nat}
    (lower : DisjointRead 0x7000 (driverSP.toNat - 0x7000) p k)
    (args : DisjointRead (driverSP + 8) 32 p k)
    (fresh : DisjointRead sumPtr 32 p k) :
    readLE t.mem p k = readLE s.mem p k := by
  rw [← grant.req.caller.1] at lower args
  rw [grant.mem, sumMemory, streamPrivate_frame _ _ _ _ _ lower,
    sumSpills_frame _ _ _ _ args, ShaStream.sum_frame _ _ _ _ _ fresh]

/-- All originally protected reads remain intact after the operation. -/
theorem WireSumGrant.kept (grant : WireSumGrant baseMem scratch prior s t) :
    Core.Heap.Preserved live old 296 s.mem t.mem := by
  intro a k access safe
  apply grant.read (outside (by decide) (by decide) access safe)
    (outside (by decide) (by decide) access safe)
  intro j hj
  have low := (access.2 j hj).1
  have high : 0x4000000 ≤ sumPtr.toNat := by decide
  have top : sumPtr.toNat + 32 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_sub]
  omega

/-- Reading the three returned words as a slice yields precisely the
first digest. The spill words and private scratch cannot change a byte. -/
theorem WireSumGrant.argument (grant : WireSumGrant baseMem scratch prior s t) :
    ShaReply.argument t.mem (t.regs 10) (t.regs 11) = Sha256.sha256 prior := by
  rw [grant.slice.1, grant.slice.2.1, grant.mem, sumMemory]
  apply ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide)
  intro j hj
  have short := hj.trans_le (Sha256.sha256_length prior).le
  have low : DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) sumPtr 32 := by
    rw [grant.req.caller.1]; exact separate (by decide) (by decide) (by decide)
  have args : DisjointRead (s.regs 2 + 8) 32 sumPtr 32 := by
    rw [grant.req.caller.1]; exact separate (by decide) (by decide) (by decide)
  rw [(streamPrivate_frame _ _ _).byte low short,
    (sumSpills_frame _ _).byte args short, grant.req.ptr]
  exact grant.req.ready.stream.sum_byte sumPtr j hj

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
