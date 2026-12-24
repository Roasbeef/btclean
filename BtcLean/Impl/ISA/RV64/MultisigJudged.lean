import BtcLean.Impl.ISA.RV64.MultisigJudge

/-!
  # The key of a pair in the walk of btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * From the encoding check of the key every run goes back to the head of the
    walk. The signature counts as matched if and only if the Script rule
    accepts it for the key and the script code.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend.TxRead (count)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src rec : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost more i j : Nat} {flags : Script.Flags} {ctx : SpendContext}
  {script code : List UInt8} {start : Memory} {recs : List Word} {key sig : Item} {s : State}
  {method : UInt8}

/-- The context of the Script rule describes the transaction in the engine. -/
def Signs (ctx : SpendContext) (c : Call) (index : Nat) (start : Memory) : Prop :=
  ctx.tx.body = Spend.TxRead.body start (c.vm + 8) ∧ ctx.index = index ∧
    index < count start (c.vm + 8 + 8)

/-- From the encoding check of the key to the head of the walk. -/
theorem Asking.judge
    (at_ : Asking p H I sp depth c flags start keys sigs recs src cap code cost i j key sig
      method s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig)
    (last : sig.bytes.getLast? = some method) (fine : Spend.derFault flags sig.bytes = none)
    (signs : Signs ctx c index start) (codeParses : Spend.Parses code)
    (total : cost + (V.fee + Legacy.callCost H S code.length start (c.vm + 8) + V.fee) ≤ more)
    (room : more ≤ H.room start) (moves : Moves p lib) (alloc : Allocates p lib H)
    (make : Creates p lib H) (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S)
    (parses : Ecdsa.Parses p lib H V) (verifies : Ecdsa.Verifies p lib H V) :
    Served p lib (Moved p H I sp depth c flags ctx start keys sigs recs src cap script code more
      i j) s := by
  have first := turn.first
  have h := at_.memory
  refine (key_checked env frame h rfl at_.pc at_.back (by decide) at_.stack at_.thread
    at_.engine at_.slice).bind fun ⟨_, r1, m1⟩ ⟨⟨⟨pc1, sp1, g1⟩, h1, spent1⟩, nil⟩ => ?_
  change Served p lib _ _
  have kind1 := h.byte (off := 84) (n := 4) spent1 (by decide) (by decide)
  dsimp only at pc1 sp1 g1 h1 spent1 nil kind1
  subst pc1
  refine .block (askKeyParse (r := r1) (env.seat h1.paused.frame frame) sp1 nil
    (h1.paused.words.get rfl) (h1.paused.words.get rfl) (h1.paused.words.get rfl))
    fun u ⟨pc2, link2, sp2, g2, a0, a1, a2, mem2⟩ => ?_
  rw [← mem2] at h1 kind1
  refine (key_parsed env frame h1 rfl (turn.key_at env) pc2 link2 (by decide) sp2 (g2.trans g1)
    ⟨a0, a1, a2⟩ (by omega) parses).bind fun ⟨_, r3, m3⟩ ⟨⟨⟨pc3, sp3, g3⟩, h3, spent3⟩, bit⟩ => ?_
  change Served p lib _ _
  have kind3 := (h1.byte (off := 84) (n := 4) spent3 (by decide) (by decide)).trans
    (kind1.trans at_.kind)
  dsimp only at pc3 sp3 g3 h3 spent3 bit kind3
  subst pc3
  have seat := env.seat h3.paused.frame frame
  have fewer := h3.pick (q := passWords c keys sigs src cap code.length i j) rfl
  have kept := kept_of fewer.paused.words
  cases ok : Spend.keyParses key.bytes with
  | false =>
    rw [ok] at bit
    refine .block (badKey (r := r3) seat sp3 kept bit) fun u ⟨pc4, g4, walk4, used4, mem4⟩ => ?_
    rw [← mem4] at h3
    refine .block ((h3.pick rfl).back env frame pc4 (g4.trans g3) walk4 used4
      (Nat.le_of_lt first) turn.second) fun v head => .done ⟨i, head.raise (by omega), ?_⟩
    exact turn.unmatched (.inr fine) (Spend.checkEcdsa_unparsed (.inl ok))
  | true =>
    rw [ok] at bit
    have version : readLE m3 (c.vm + 392) 8 = 0 := (h3.paused.frame.read
      (by simpa [BitVec.add_assoc] using env.fixed.2.2.field 8 8 (by decide))).trans env.legacy.1
    have idx : readLE m3 (c.vm + 72) 8 = word index :=
      (h3.paused.frame.read (env.fixed.1.field 72 8 (by decide))).trans env.index
    refine .block (askDigest (r := r3) seat sp3 kept bit version idx kind3)
      fun u ⟨pc4, link4, sp4, g4, b0, b1, b2, b3, b4, b5, mem4⟩ => ?_
    rw [← mem4] at h3
    refine (digest_run env frame h3 rfl pc4 link4 sp4 (g4.trans g3) ⟨b0, b1, b2⟩ b3 b4 b5
      codeParses signs.2.2 (by omega) moves alloc make copies hashes).bind
      fun v ⟨⟨⟨pc5, sp5, g5⟩, h5, spent5⟩, size, stored, source⟩ => ?_
    change Served p lib _ _
    refine (h5.verify env frame turn pc5 sp5 g5 size stored source (by omega) verifies).mono
      fun w head => ⟨_, head.raise (by omega), ?_⟩
    have check := Spend.checkEcdsa_legacy (ctx := ctx) (code := code) (key := key.bytes) last
    rw [signs.1, signs.2.1] at check
    rw [← check]
    cases good : ctx.checkEcdsa sig.bytes key.bytes code .base with
    | true => exact turn.matched (.inr fine) good
    | false => exact turn.unmatched (.inr fine) good

end BtcLean.Impl.ISA.RV64.Multisig
