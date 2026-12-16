import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSumGrant

/-!
  # The actual x86-64 first SHA digest in memory

  Checked claims:
  * The four argument spills and the entire private stack avoid each byte of the returned digest.
  * The caller retains the driver text and higher stack slots.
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

/-- All four saved words lie in the incoming caller area above the link. -/
theorem sumSpills_frame (s : State) (m : Memory) :
    Framed m (sumSpills s m) (s.regs 4 + 8) 32 := by
  intro addr n gap
  have field (off : Nat) (fits : off + 8 ≤ 32) :
      DisjointRead (s.regs 4 + word (8 + off)) 8 addr n := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact gap.storeField off 8 fits
  dsimp only [sumSpills]
  erw [(field 24 (by decide)).read_store, (field 8 (by decide)).read_store,
    (field 16 (by decide)).read_store, (field 0 (by decide)).read_store]

/-- Reads outside the scratch, spills and allocation see the original memory. -/
theorem WireSumGrant.read (grant : WireSumGrant p scratch prior s t) {a : Word} {k : Nat}
    (lower : DisjointRead 0x7000 (shaScratch driverSP) a k)
    (args : DisjointRead (driverSP + 8) 32 a k)
    (fresh : DisjointRead sumPtr 32 a k) :
    readLE t.mem a k = readLE s.mem a k := by
  rw [← grant.req.caller.1] at lower args
  rw [grant.mem, sumMemory, clobber_frame _ _ _ _ _ lower, sumSpills_frame _ _ _ _ args,
    ShaStream.sum_frame _ _ _ _ _ fresh]

/-- The driver and its saved links lie outside all effects of Sum. -/
theorem WireSumGrant.held (grant : WireSumGrant p scratch prior s t) :
    DriverHeld t.mem := by
  have frame : HashFrame s.mem t.mem 544 := by
    intro a k stack digest
    exact grant.read (stack.storeField 0 (shaScratch driverSP) (by decide))
      (stack.storeField (shaScratch driverSP + 8) 32 (by decide))
      (digest.storeField 512 32 (by decide))
  apply grant.req.held.after (frame.kept (by decide))
  · exact grant.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  intro a lo hi
  exact grant.read (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inr (hi.trans (by decide))))

/-- All 32 result bytes are those of the first hash on the transmitted preimage. -/
theorem WireSumGrant.argument (grant : WireSumGrant p scratch prior s t) :
    ShaReply.argument t.mem (t.regs 0) (t.regs 3) = Sha256.sha256 prior := by
  rw [grant.slice.1, grant.slice.2.1, grant.mem, sumMemory]
  apply ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide)
  intro j hj
  have short := hj.trans_le (Sha256.sha256_length prior).le
  have low : DisjointRead 0x7000 (shaScratch (s.regs 4)) sumPtr 32 := by
    rw [grant.req.caller.1]; exact separate (by decide) (by decide) (by decide)
  have args : DisjointRead (s.regs 4 + 8) 32 sumPtr 32 := by
    rw [grant.req.caller.1]; exact separate (by decide) (by decide) (by decide)
  rw [(clobber_frame _ _ _).byte low short, (sumSpills_frame _ _).byte args short]
  exact grant.req.stream.sum_byte sumPtr j hj

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
