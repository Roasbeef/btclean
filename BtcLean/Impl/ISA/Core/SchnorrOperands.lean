import BtcLean.Impl.ISA.Core.Bip341.Rezone
import BtcLean.Impl.ISA.Core.SchnorrPlaces
import BtcLean.Script.Spend.CheckContext

/-!
  # The operands of Core's Schnorr check

  The layout of the checker is the same on both machines. All objects lie
  outside the stack block of the function and of its calls. The function
  may fill the output cache in the execution data, so its other operands
  must not overlap that cache.

  Checked claims:
  * The operands survive every write in the stack block.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Script (CheckContext)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Bip341

/-- The bytes of the execution data that cache the hash of the output
signed by SINGLE. -/
def outputCache (exec : Word) : List (Word × Nat) := [(exec + 88#64, 32), (exec + 120#64, 1)]

/-- The ranges outside the stack that a successful check may change: the output
cache in the execution data, and the lock and the marks of the signature
cache. -/
def SchnorrPlaces.spare (P : SchnorrPlaces) : List (Word × Nat) := outputCache P.exec ++ P.idle

/-- The operands for the input that `ctx` verifies. -/
structure SchnorrOperands (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory)
    (P : SchnorrPlaces) (ctx : CheckContext) (input : TxIn) (out : TxOut)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : Prop where
  /-- The checker is a caller range. -/
  checker : Foreign ok z sp P.this 40
  /-- It is aligned. -/
  checkerEven : P.this.toNat % 8 = 0
  /-- It starts with the address of the virtual table. -/
  first : readLE m P.this 8 = P.table
  /-- The transaction. -/
  body : readLE m (P.this + 8#64) 8 = P.tx
  /-- The index of the input. -/
  index : (readLE m (P.this + 20#64) 4).truncate 32 = BitVec.ofNat 32 ctx.index
  /-- The prepared hashes. -/
  data : readLE m (P.this + 32#64) 8 = P.data
  /-- They are present. -/
  present : P.data ≠ 0
  /-- The entry of the virtual table is a caller range. -/
  entry : Foreign ok z sp (P.table + 56#64) 8
  /-- It is aligned. -/
  entryEven : (P.table + 56#64).toNat % 8 = 0
  /-- The signature is a caller range. -/
  signature : Foreign ok z sp P.sig P.len.toNat
  /-- So is the key. -/
  key : Foreign ok z sp P.key 32
  /-- The transaction. -/
  transaction : Operands ok z sp m P.tx P.row ctx.index ctx.tx.body input
  /-- The prepared hashes cover it. -/
  prepared : Prepared ok z sp m P.data P.coin P.script ctx.index ctx.tx.body ctx.spentOutputs out
  /-- The execution data holds the annex and the extension. -/
  given : ExecData ok z sp m P.exec ctx.index ctx.tx.body annex ext
  /-- The output cache overlaps neither the checker nor the table entry. -/
  cacheTable : Clear (outputCache P.exec) P.this 8 ∧
    Clear (outputCache P.exec) (P.table + 56#64) 8
  /-- The two caches do not overlap the signature. -/
  cacheSignature : Clear P.spare P.sig P.len.toNat

variable {ok : Word → Prop} {z : Word × Nat} {sp : Word} {m heap : Memory} {P : SchnorrPlaces}
  {ctx : CheckContext} {input : TxIn} {out : TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension} {os : List (Word × Nat)}

/-- The operands survive every write in the block. -/
theorem SchnorrOperands.after (h : SchnorrOperands ok z sp m P ctx input out annex ext)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    SchnorrOperands ok z sp heap P ctx input out annex ext := by
  have field (o k : Nat) (fits : o + k ≤ 40) := (h.checker.field o k fits).keep keep fit
  exact { h with
    first := ((h.checker.head 8 (by decide)).keep keep fit).trans h.first
    body := (field 8 8 (by decide)).trans h.body
    index := (congrArg (·.truncate 32) (field 20 4 (by decide))).trans h.index
    data := (field 32 8 (by decide)).trans h.data
    transaction := h.transaction.after keep fit
    prepared := h.prepared.after keep fit
    given := h.given.after keep fit }

end BtcLean.Impl.ISA.Core
