import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacySelect

/-!
  # The selected RV64 signature hash branch

  Begin with the transaction and checker that actually reached the
  linked call. Both vector counts, the two inverse words and the guard
  come from that image. Neither branch assumes a digest.

  Checked claims:
  * The selected call executes to the constant copy or the hash writer.
  * It preserves the checker frame and every byte outside its own stack.
  * The original mode and all saved words survive the final mode store.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {hash signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

/-- The first legacy branch chooses between the constant at offset
1278 and the hash writer at offset 166. -/
def hashDestination (body : TxBody) (i : Nat) (method : UInt8) : Word :=
  coreRV64SignatureHashBase +
    (if isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i then 1278 else 166)

/-- A checked run from the original hash entry through the first legacy
decision carries the live arguments and the exact resulting frame. -/
structure AtHashChoice (body : TxBody) (i : Nat) (method : UInt8) (s t : State) : Prop where
  /-- Every instruction and data access from the entry was checked. -/
  path : CheckedTrace permissions s t
  /-- The next PC is the destination for the selected output and mode. -/
  pc : t.pc = hashDestination body i method
  /-- The live registers retain all arguments needed on either path. -/
  regs : HashChosen s.regs t.regs i
  /-- The branch has written only the saved words and masked mode. -/
  mem : t.mem = saveMode (hashSave s.mem s.regs) method

variable {body : TxBody}

/-- The mode store and the prologue change only the private hash frame. -/
theorem AtHashChoice.frame (h : AtHashChoice body i method s t) :
    Framed s.mem t.mem hashFrame 832 := by
  rw [h.mem]
  exact Framed.write (by decide) (hashSave_frame _ _)

/-- All checker registers and original arguments remain in their slots
after the hash routine saves the masked mode. -/
theorem AtHashChoice.saved (h : AtHashChoice body i method s t) :
    HashSaved s.regs t.mem := by
  rw [h.mem]
  simpa (disch := decide) only [HashSaved, saveMode, store64, DisjointRead.read_field] using
    hashSave_words s.mem s.regs

/-- The masked and original modes occupy separate slots at the chosen destination. -/
theorem AtHashChoice.modes (h : AtHashChoice body i method s t)
    (full : s.regs 14 = word method.toNat) :
    readLE t.mem (hashFrame + 8) 8 = (word method.toNat &&& 31) ∧
    readLE t.mem (hashFrame + 48) 8 = word method.toNat := by
  have saved := h.saved
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, orig⟩ := saved
  exact ⟨by rw [h.mem, saveMode, Scan.read_eight], orig.trans full⟩

/-- A protected caller region supplies the transaction used by both the
initial hash frame and the branch on method and output count. -/
theorem AtSignatureHash.chooseKeeping [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtSignatureHash hash signature key ptr address array
      r q method s t)
    (preserve : ∀ {heap}, ImageAt hash heap →
      Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image tx.body i coin) heap)
    (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (size : hash.length = 20) :
    ∃ u, AtHashChoice tx.body i method t u := by
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  have entry := h.selectedWith (preserve h.memory.inputs.image) limits selected size
  have image := h.memory.inputs.image
  obtain ⟨a, start, atTest, args, saved⟩ := hashStart entry.mapped entry.executable h.args.2.1
    entry.transaction entry.index entry.body.toHeaderAt limits valid (image.inverseThirteen size)
    (image.field size rfl (by decide)) h.memory.inputs.guard
  rw [← entry.pc] at start
  have live := image.trace start
  have fields := Core.Legacy.fields limits selected (preserve live)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, orig⟩ := hashSave_words t.mem t.regs
  have mode : readLE a.mem (hashFrame + 48) 8 = word method.toNat := by
    rw [saved, orig, entry.mode]
  obtain ⟨u, path, pc, regs, mem⟩ := hashSelect (start.mapped entry.mapped entry.executable.2)
    entry.executable args entry.version mode fields.2.toHeaderAt limits valid
    (live.inverseFive size)
  rw [← atTest] at path
  exact ⟨u, start.trans path, pc, regs, by rw [mem, saved]⟩

/-- From the selected call, the checked branch reaches the hash writer
or the constant copy for the actual output count and method. -/
theorem AtSignatureHash.choose
    (h : AtSignatureHash (supplied := caller tx i coin) hash signature key ptr address array
      r q method s t) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (size : hash.length = 20) :
    ∃ u, AtHashChoice tx.body i method t u := by
  let supplied := caller tx i coin
  exact h.chooseKeeping (fun image => image.keepsCaller size) limits selected size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
