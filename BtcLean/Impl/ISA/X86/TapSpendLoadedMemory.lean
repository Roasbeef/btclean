import BtcLean.Impl.ISA.Core.TagContext
import BtcLean.Impl.ISA.Core.TaprootLoader
import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.CoreTapscriptImages
import BtcLean.Impl.ISA.X86.CacheLoaded
import BtcLean.Impl.ISA.X86.HashParts
import BtcLean.Impl.ISA.X86.WitnessLoadedMemory

/-!
  # The parts of a Taproot spend in the concrete memory on x86-64

  The loader of the witness proofs lacks the code of the Taproot rules. Here
  the caller supplies, at their linked addresses, the functions for Schnorr
  signatures, for the commitment and for OP_SUCCESS, the two entries of the
  checker's method table for Schnorr signatures and the four hash contexts of
  the Taproot tags. It also supplies all spent outputs and the BIP341 hashes.

  Checked claims:
  * `tapInstalled`: each of these parts is there after the loader has run.
  * `revealedData`, `revealedSpent`: so are the checker, the witness, the
    spent outputs and the BIP341 hashes, for every transaction and every
    witness within the size limits.
  * `cachingInstalled`, `revealedCache`: so are the code and the method table
    of the caching checker and its signature cache.
  * `revealedKeeps`: the transaction stays as it is.
  * `revealedCode`: the functions for witness programs are there too.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheLoader (Ready cacheInstalled cacheMemory cachePlace cache_kept
  ready)
open BtcLean.Impl.ISA.Core.Legacy (Installed)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits spentInstalled spentMemory spentParts
  spentPlace tagSegment)
open BtcLean.Impl.ISA.Core.WitnessLoader (WitnessLimits dataOrdered dataParts dataPlace)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Script (CheckContext)
open Verify.SequencePool (permissions)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {ctx : CheckContext} {coin : Coin}
  {items : List (List UInt8)} {body : TxBody} {i : Nat} {a v table : Word} {code : Array (BitVec 8)}
  {ls : List Segment} {seen : Option LoadedCache}

/-- The Taproot functions, the two entries of the method table for Schnorr
signatures and the four tag contexts, in the order of their addresses. -/
def tapParts : List Segment :=
  [.image coreAMD64XOnlyPubKeyCtorBase coreAMD64XOnlyPubKeyCtor,
    .image coreAMD64XOnlyVerifySchnorrBase coreAMD64XOnlyVerifySchnorr,
    .image coreAMD64ComputeTapTweakHashBase coreAMD64ComputeTapTweakHash,
    .image coreAMD64XOnlyCheckTapTweakBase coreAMD64XOnlyCheckTapTweak,
    .image coreAMD64ComputeTapbranchHashBase coreAMD64ComputeTapbranchHash,
    .image coreAMD64ComputeTaprootMerkleRootBase coreAMD64ComputeTaprootMerkleRoot,
    .image coreAMD64ComputeTapleafHashBase coreAMD64ComputeTapleafHash,
    .image coreAMD64SignatureHashSchnorrBase coreAMD64SignatureHashSchnorr,
    .image coreAMD64CheckSchnorrSignatureBase coreAMD64CheckSchnorrSignature,
    .image coreAMD64IsOpSuccessBase coreAMD64IsOpSuccess,
    .image coreAMD64SecpXOnlyParseBase coreAMD64SecpXOnlyParse,
    .image coreAMD64SecpXOnlyTweakCheckBase coreAMD64SecpXOnlyTweakCheck,
    .image coreAMD64SecpSchnorrVerifyBase coreAMD64SecpSchnorrVerify,
    .field (coreAMD64TransactionCheckerSlot + 8) coreAMD64TransactionCheckerRelocations[2],
    .field (coreAMD64TransactionCheckerSlot + 56) coreAMD64TransactionCheckerRelocations[8],
    tagSegment coreAMD64HasherTapTweak "TapTweak", tagSegment coreAMD64HasherTapBranch "TapBranch",
    tagSegment coreAMD64HasherTapLeaf "TapLeaf", tagSegment coreAMD64HasherTapSighash "TapSighash"]

/-- The caller's memory with these parts. -/
def tapped (m : Memory) : Memory := Segment.loadWith m tapParts

/-- The caller's memory for input `ctx.index`: the transaction, the witness,
the spent outputs, the prepared hashes, the signature cache `seen` if there is
one, the block functions of the hashes, the code of the caching checker, the
code of the Taproot rules and the parts of an exception. -/
def revealed (seen : Option LoadedCache) (ctx : CheckContext) (coin : Coin)
    (items : List (List UInt8)) : Memory :=
  thrown (tapped (cached (hashed (cacheMemory (spentMemory (witnessedBy (methodsOf seen) ctx.tx.body
    ctx.index coin items) ctx.tx.body ctx.spentOutputs) seen))))

/-- The parts do not overlap. -/
private theorem tapOrdered : Segment.ordered 0 tapParts = true := by decide +kernel

/-- The addresses of the parts and of the data of the spend. -/
private def tapRanges : List (Nat × Nat) :=
  (0x3600000, 0x90000000) :: tapParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

/-- They are free. -/
private theorem tapFree : Free tapRanges := by decide +kernel

/-- All parts lie among the linked images. -/
private theorem tapPlace : ∀ s ∈ tapParts,
    0x50000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by decide +kernel

/-- The segments share no byte, and neither wraps. -/
private def apartSegs (s t : Segment) : Bool :=
  decide ((s.start.toNat + s.size ≤ t.start.toNat ∨ t.start.toNat + t.size ≤ s.start.toNat) ∧
    s.start.toNat + s.size ≤ 2 ^ 63 ∧ t.start.toNat + t.size ≤ 2 ^ 63)

/-- The parts of an exception lie elsewhere. -/
private theorem tapThrow : ∀ s ∈ tapParts, ∀ t ∈ throwParts, apartSegs s t = true := by
  decide +kernel

/-- So do the functions for witness programs. -/
private theorem codeThrow : ∀ s ∈ codeParts, ∀ t ∈ throwParts, apartSegs s t = true := by
  decide +kernel

/-- The functions for witness programs and the Taproot parts lie apart. -/
private theorem codeTap : ∀ s ∈ codeParts, ∀ t ∈ tapParts, apartSegs s t = true := by
  decide +kernel

/-- The code and the table of the caching checker lie apart from all of
these. -/
private theorem cacheApart : ∀ s ∈ cachingParts, ∀ t ∈ throwParts ++ tapParts,
    apartSegs s t = true := by decide +kernel

/-- Also from the functions for witness programs. -/
private theorem codeCache : ∀ s ∈ codeParts, ∀ t ∈ cachingParts, apartSegs s t = true := by
  decide +kernel

/-- And from the block functions of the hashes and their data. -/
private theorem codeHash : ∀ s ∈ codeParts, ∀ t ∈ hashParts, apartSegs s t = true := by
  decide +kernel

/-- The addresses of the caching checker. -/
private def cacheRanges : List (Nat × Nat) :=
  cachingParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

/-- They are free. -/
private theorem cacheFree : Free cacheRanges := by decide +kernel

/-- The functions for witness programs lie below the transaction. -/
private theorem codePlace : ∀ s ∈ codeParts,
    0x5000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x2400000 := by decide +kernel

/-- The functions for witness programs do not overlap. -/
private theorem codeOrdered : Segment.ordered 0 codeParts = true := by decide +kernel

/-- The address of a byte in a segment that does not wrap. -/
private theorem byteAt {s : Segment} {j : Nat} (fit : s.start.toNat + s.size ≤ 2 ^ 63)
    (lt : j < s.size) : (s.start + word j).toNat = s.start.toNat + j := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A byte outside every segment keeps the value of the memory below. -/
private theorem keptAt {x : Word}
    (away : ∀ t ∈ ls, t.start.toNat + t.size ≤ x.toNat ∨
      (x.toNat < t.start.toNat ∧ t.start.toNat + t.size ≤ 2 ^ 64)) :
    Segment.loadWith m ls x = m x :=
  Segment.outsideWith fun t mem => by
    have := away t mem
    rw [BitVec.toNat_sub]
    omega

/-- A byte of a segment that lies apart from every other one keeps its
value. -/
private theorem keptSeg {s : Segment} (away : ∀ t ∈ ls, apartSegs s t = true) {j : Nat}
    (lt : j < s.size) : Segment.loadWith m ls (s.start + word j) = m (s.start + word j) := by
  refine keptAt fun t mem => ?_
  have h := of_decide_eq_true (away t mem)
  rw [byteAt h.2.1 lt]
  omega

/-- Each part is there after the loader has run. -/
theorem tapInstalled (small : pk.length ≤ 10000) :
    Installed (memory (carried (revealed seen ctx coin items)) empty sig pk) tapParts := by
  intro s mem j lt
  have place := tapPlace s mem
  have at_ := byteAt (by omega) lt
  exact (free_of tapFree small (r := (s.start.toNat, s.start.toNat + s.size))
    (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)) (by omega) (by omega)).trans
    ((keptSeg (fun t other => tapThrow s mem t other) lt).trans
      (Segment.installedWith tapOrdered mem j lt))

/-- So each listed function. -/
theorem tapImage (small : pk.length ≤ 10000) (listed : Segment.image a code ∈ tapParts) :
    Mapped a code (memory (carried (revealed seen ctx coin items)) empty sig pk) :=
  tapInstalled small _ listed

/-- So each listed word. -/
theorem tapField (small : pk.length ≤ 10000) (listed : Segment.field a v ∈ tapParts) :
    readLE (memory (carried (revealed seen ctx coin items)) empty sig pk) a 8 = v :=
  (tapInstalled small).wordAt listed

/-- The code and the method table of the caching checker are there too. -/
theorem cachingInstalled (small : pk.length ≤ 10000) :
    Installed (memory (carried (revealed seen ctx coin items)) empty sig pk) cachingParts := by
  intro s mem j lt
  have place := cachingPlace s mem
  have at_ := byteAt (by omega) lt
  exact (free_of cacheFree small (r := (s.start.toNat, s.start.toNat + s.size))
    (List.mem_map_of_mem mem) (by omega) (by omega)).trans
    ((keptSeg (fun t other => cacheApart s mem t (List.mem_append_left _ other)) lt).trans
      ((keptSeg (fun t other => cacheApart s mem t (List.mem_append_right _ other)) lt).trans
        (Segment.installedWith cachingOrdered mem j lt)))

/-- An address outside the code and the table of the caching checker keeps its
byte. -/
private theorem cached_kept {x : Word} (away : x.toNat < 0x50000 ∨ 0x1000000 ≤ x.toNat) :
    cached m x = m x := keptAt fun t other => by
  have := cachingPlace t other
  omega

/-- The data of the spend in the caller's memory are there after the loader
has run. -/
private theorem lifted (small : pk.length ≤ 10000) (h : Installed m ls)
    (place : ∀ s ∈ ls, 0x3600000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x90000000) :
    Installed (memory (carried (thrown (tapped (cached (hashed m))))) empty sig pk) ls := by
  intro s mem j lt
  have range := place s mem
  have at_ := byteAt (by omega) lt
  refine (free_of tapFree small (r := (0x3600000, 0x90000000)) List.mem_cons_self (by omega)
    (by omega)).trans ((thrown_kept (.inr (by omega))).trans ((keptAt fun t other => ?_).trans
      ((cached_kept (.inr (by omega))).trans
        ((hashed_kept (.inr (by omega))).trans (h s mem j lt)))))
  have := tapPlace t other
  omega

/-- The checker and the witness are in the caller's memory. -/
private theorem witnessedData (limits : WitnessLimits items) :
    Installed (witnessedBy table body i coin items) (dataParts table body i coin items) := by
  intro s mem j lt
  have place := dataPlace limits s mem
  exact (thrown_kept (.inr (by rw [byteAt (by omega) lt]; omega))).trans
    (Segment.installedWith (dataOrdered limits) mem j lt)

/-- The checker and the witness are there after the loader has run. -/
theorem revealedData (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (witness : WitnessLimits items) :
    Installed (memory (carried (revealed seen ctx coin items)) empty sig pk)
      (dataParts (methodsOf seen) ctx.tx.body ctx.index coin items) :=
  lifted small (Core.CacheLoader.dataInstalled
    (Core.TaprootLoader.dataInstalled (witnessedData witness) outputs witness) witness)
    fun s mem => by
      have := dataPlace witness s mem
      omega

/-- So are the spent outputs and the BIP341 hashes. -/
theorem revealedSpent (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs) :
    Installed (memory (carried (revealed seen ctx coin items)) empty sig pk)
      (spentParts ctx.tx.body ctx.spentOutputs) :=
  lifted small (Core.CacheLoader.spentInstalled (spentInstalled outputs) outputs) fun s mem => by
    have := spentPlace outputs s mem
    omega

/-- So is the signature cache. -/
theorem revealedCache (small : pk.length ≤ 10000) {one : LoadedCache} (some : seen = some one) :
    Ready (memory (carried (revealed seen ctx coin items)) empty sig pk) one :=
  ready (lifted small (by rw [some]; exact cacheInstalled) fun s mem => by
    have := cachePlace s mem
    omega)

/-- The transaction is in the caller's memory. -/
private theorem witnessedTx (limits : WitnessLimits items) :
    Keeps Core.Legacy.region (Core.Legacy.image body i coin)
      (witnessedBy table body i coin items) := by
  intro a inside
  unfold Core.Legacy.region at inside
  refine (thrown_kept (by omega)).trans ((keptAt fun t mem => ?_).trans (keptAt fun t mem => ?_))
  · have := dataPlace limits t mem
    omega
  · have := codePlace t mem
    omega

/-- The transaction stays as it is. -/
theorem revealedKeeps (outputs : SpentLimits ctx.spentOutputs) (witness : WitnessLimits items) :
    Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (carried (revealed seen ctx coin items)) := by
  intro a inside
  refine (carriedKeeps a inside).trans ?_
  unfold Core.Legacy.region at inside
  refine (thrown_kept (by omega)).trans ((keptAt fun t mem => ?_).trans
    ((cached_kept (by omega)).trans ((hashed_kept (by omega)).trans (Core.CacheLoader.txKept
      (Core.TaprootLoader.txKept (witnessedTx witness) outputs) a (by
        unfold Core.Legacy.region
        omega)))))
  have := tapPlace t mem
  omega

/-- The functions for witness programs are there after the loader has run. -/
theorem revealedCode (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (limits : WitnessLimits items) :
    Witness.Linked permissions (memory (carried (revealed seen ctx coin items)) empty sig pk) :=
  fun k => by
    have listed : Segment.image k.base k.image ∈ codeParts := by
      cases k <;> simp [codeParts]
    have place := codePlace _ listed
    refine ⟨fun j lt => ?_, ?_⟩
    · have seg := byteAt (s := Segment.image k.base k.image) (by omega) lt
      have at_ : (k.base + word j).toNat = k.base.toNat + j := seg
      have start : (Segment.image k.base k.image).start.toNat = k.base.toNat := rfl
      change 0x5000 ≤ k.base.toNat ∧ k.base.toNat + k.image.size ≤ 0x2400000 at place
      change j < k.image.size at lt
      refine (free small (List.mem_cons_of_mem _ (List.mem_map_of_mem listed))
        (by rw [at_]; simp [Segment.image]) (by rw [at_]; simp [Segment.image]; omega)).trans
        ((keptSeg (fun t other => codeThrow _ listed t other) lt).trans
        ((keptSeg (fun t other => codeTap _ listed t other) lt).trans
        ((keptSeg (fun t other => codeCache _ listed t other) lt).trans
        ((keptSeg (fun t other => codeHash _ listed t other) lt).trans
        ((cache_kept (.inl (by rw [seg]; omega))).trans
        ((keptAt fun t other => ?_).trans
        ((keptSeg (fun t other => codeThrow _ listed t other) lt).trans
        ((keptAt fun t other => ?_).trans (Segment.installedWith codeOrdered listed j lt)))))))))
      · have := spentPlace outputs t other
        rw [seg]
        omega
      · have := dataPlace limits t other
        rw [seg]
        omega
    · cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
