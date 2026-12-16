import BtcLean.Impl.ISA.Spend.ScriptCrypto
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchRequest

/-!
  # The primitive verification response

  Checked claims:
  * The mathematical reply consumes the measured input bytes.
  * Its seven spill words and arbitrary private stack leave the
    pushed link and all older frames intact.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


/-- The ordinary callee saves four words of the two input headers
and all three words of the digest header. -/
def cryptoSpills (f : State) : Memory :=
  let sp := f.regs 4
  let m := storeLE 8 f.mem (sp + 32) (f.regs 7)
  let m := storeLE 8 m (sp + 24) (f.regs 1)
  let m := storeLE 8 m (sp + 16) (f.regs 3)
  let m := storeLE 8 m (sp + 8) (f.regs 0)
  let m := storeLE 8 m (sp + 72) (f.regs 11)
  let m := storeLE 8 m (sp + 64) (f.regs 10)
  storeLE 8 m (sp + 56) (f.regs 9)

/-- Private callee memory below the pushed link is arbitrary. -/
def cryptoEffect (scratch : Memory) (f : State) : Memory :=
  clobber (cryptoSpills f) scratch (f.regs 4)

/-- Model a successful invocation of the ECDSA primitive at this
one verified link. Its result comes from the three received slices. -/
def cryptoReply (scratch : Memory) (f : State) : Option State := by
  letI : Decidable (cryptoReady f) := by unfold cryptoReady; infer_instance
  exact if cryptoReady f then
    some (resume f (parseBit (ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3) (f.regs 7)
      (f.regs 6) (f.regs 9) (f.regs 10))) (cryptoEffect scratch f))
  else none

/-- No caller storage beyond the nine argument words is touched. -/
theorem cryptoSpills_frame (f : State) :
    Framed f.mem (cryptoSpills f) (f.regs 4) 80 := by
  unfold cryptoSpills
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The lower private region and all seven spills leave the link
itself intact. -/
theorem cryptoEffect_link (scratch : Memory) (top : f.regs 4 = ecdsaSP) :
    readLE (cryptoEffect scratch f) ecdsaSP 8 = readLE f.mem ecdsaSP 8 := by
  rw [cryptoEffect, top, clobber_frame _ _ _ _ _
    (separate (by decide) (by decide) (by decide)), cryptoSpills, top]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store]

/-- All storage above the last spill and outside the private stack
is unchanged by every such response. -/
theorem cryptoEffect_frame (scratch : Memory) (top : f.regs 4 = ecdsaSP) :
    Framed f.mem (cryptoEffect scratch f) 0x7000 (shaScratch ecdsaSP + 80) := by
  intro a n gap
  have lo : DisjointRead 0x7000 (shaScratch ecdsaSP) a n :=
    gap.storeField 0 _ (by decide)
  rw [cryptoEffect, top, clobber_frame _ _ _ _ _ lo]
  apply cryptoSpills_frame
  rw [top]
  exact gap.storeField (shaScratch ecdsaSP) 80 le_rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
