import BtcLean.Impl.ISA.Spend.CandidateParse
import BtcLean.Impl.ISA.Spend.PushOnly
import BtcLean.Impl.ISA.X86.LoopPlugged
import BtcLean.Impl.ISA.X86.LoopRedeemJob
import BtcLean.Impl.ISA.X86.LoopSpendHash

/-!
  # btcd's Execute for every P2SH spend without witness data on x86-64

  This is the end result for P2SH. The redeem script is any script of at most
  520 bytes, for example multisig, and every opcode is covered. No opcode proof
  is assumed. The assumptions are the program in memory, the engine with its
  transaction and its two scripts, the contracts of the library, and enough
  stack and heap.

  Checked claims:
  * Execute returns nil if and only if `scriptCheck` accepts the input. A redeem
    script that btcd cannot parse is an error for both.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

/-- The opcode proofs of all threads give what Step needs in one script. -/
theorem steps_need {j : Job} {lib : Library} {f : Fees} {ctx : SpendContext} {F : Nat}
    {mark : Word} (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (spend : ∀ I m, j.extra I m → SpendGiven j.p ctx j.pl.vm I m mark)
    (r : Runtime j.p lib j.H f) (user : Canonical j.p) (P : Prices j f)
    (base : j.ctx.sigVersion = .base) (checker : j.ctx.checker = ctx.signatureChecker none none)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (more : ∀ n ≤ 29, j.fee + (j.H.charge n + j.H.charge 24) ≤ F) :
    StepNeeds ((j.pay F).under 248) lib f.stack where
  code _ _ h := (image _ _ h).step
  error _ _ h := (image _ _ h).error r
  runs := execute_every (obligations image spend r user P (by rw [base]; decide)
    (fun kind => by rw [base] at kind; cases kind) checker list more)
    fun _ _ h => (image _ _ h).executes
  deep := by
    have : 2200 + f.stack ≤ j.need := P.deep
    change 112 ≤ j.need + 248 ∧ f.stack ≤ j.need + 248
    omega
  few := list.1

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {flags : Script.Flags}
  {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {pl : Place} {S : Scripts}
  {base F need c : Nat} {w : Turn} {link : Word} {s : State}

/-- The loop has everything it needs for the P2SH spend `ctx`. -/
theorem redeem_needs {ctx : SpendContext} (r : Runtime p lib H f)
    (grows : PayToHash.Grows p lib H f.stack) (user : Canonical p) (two : pl.count = 2)
    (tap : pl.tap = 0) (lined : pl.table.toNat % 8 = 0)
    (P : ∀ (pl' : Place) script, pl'.vm = pl.vm → script.length ≤ 10000 →
      Prices ((redeemJob p H flags ctx pl S base need).next
        ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (parsed : ∀ i < 2, Spend.Parses (S i).1) (size : (S 0).1.length ≤ 10000)
    (lock : isPayToScriptHash (S 1).1 = true) :
    RedeemNeeds (redeemJob p H flags ctx pl S F (need + 248)) lib f.stack f.stack f.stack f.hash c
      S := by
  have deep : 2200 + f.stack ≤ need := (P pl [] rfl (by simp)).deep
  have le : base ≤ F := (Nat.le_add_right _ _).trans (more 0 (by decide))
  have steps (pl' : Place) (script : List UInt8) (vm : pl'.vm = pl.vm)
      (short : script.length ≤ 10000)
      (list : pl'.count < 2 ^ 63 ∧ (pl'.table + word (24 * pl'.index)).toNat % 8 = 0) :
      StepNeeds ((redeemJob p H flags ctx pl S F (need + 248)).next
        ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl') lib f.stack :=
    steps_need (j := (redeemJob p H flags ctx pl S base need).next
        ⟨flags, .base, ctx.signatureChecker none none, script⟩ pl')
      (fun _ _ h => h.inputs.image) (fun _ _ h => vm ▸ h.inputs.spend) r user
      (P pl' script vm short)
      rfl rfl list more
  have even (table : Word) (k : Nat) (h : table.toNat % 8 = 0) :
      (table + word (24 * k)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  exact {
    turn := {
      code := fun _ _ h => h.inputs.image.step
      loop := fun _ _ h => h.inputs.image.text (by simp [loopTexts])
      clear := fun _ _ h => h.inputs.image.clear r
      error := fun _ _ h => h.inputs.image.error r
      deep := by change 208 + f.stack ≤ need + 248 ∧ 272 ≤ need + 248; omega
      few := by change pl.count < 2 ^ 61; omega
      version := fun _ _ h => h.inputs.spend.version
      entry := fun _ _ h => h.inputs.entry
      parsed := by change ∀ i < pl.count, _; rw [two]; exact parsed
      base := ⟨rfl, tap⟩ }
    hash := {
      image := fun _ _ h => h.image
      calls := {
        makes := (r.signing (fun _ => False) fun _ => 0).makes
        slices := (r.signing (fun _ => False) fun _ => 0).slices
        compares := (r.signing (fun _ => False) fun _ => 0).compares
        boxes := (r.signing (fun _ => False) fun _ => 0).boxes
        concats := r.joins
        grows := grows
        hashes := r.hash160 }
      deep := by change 272 + f.stack ≤ need + 248 ∧ 312 ≤ need + 248; omega }
    check := fun _ _ h => h.inputs.image.final r
    steps := fun i lt => steps _ _ rfl (by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact size
      · obtain ⟨tail, eq, length⟩ := scriptHash_head lock
        change (S 1).1.length ≤ 10000
        rw [eq, List.length_cons, List.length_cons, length]
        decide) ⟨by change pl.count < 2 ^ 63; omega, even _ _ lined⟩
    redeem := fun table text cap script lined short _ =>
      steps _ _ rfl (short.trans (by decide)) ⟨by change 3 < 2 ^ 63; decide, even _ _ lined⟩
    mark := fun _ _ h => h.inputs.spend.mark
    two := two
    lock := lock
    deep := by change 352 + f.stack ≤ need + 248; omega
    pay := fun n le' => by
      have : 4 * H.charge 24 + H.charge 1 + H.charge n ≤ base :=
        (P pl [] rfl (by simp)).small n le'
      change H.charge n + H.charge 24 ≤ F
      omega
    copy := copy }

/-- btcd's Execute agrees with the Script rule on every P2SH spend without witness
data. The input script has only pushes, as btcd demands before it runs a P2SH
input. -/
theorem execute_scriptHash_spend (r : Runtime p lib H f)
    (grows : PayToHash.Grows p lib H f.stack) (two : pl.count = 2) (tap : pl.tap = 0)
    (P : ∀ (pl' : Place) script, pl'.vm = pl.vm → script.length ≤ 10000 →
      Prices ((redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S base need).next
        ⟨flags, .base, SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none,
          script⟩ pl') f)
    (more : ∀ n ≤ 29, base + (H.charge n + H.charge 24) ≤ F)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = (S 0).1)
    (right : coin.output.scriptPubKey.code.val = (S 1).1) (size : (S 0).1.length ≤ 10000)
    (push : isPushOnly (S 0).1 = true) (lock : isPayToScriptHash (S 1).1 = true)
    (active : flags.p2sh = true)
    (legacy : flags.witness = false ∨ tx.inputWitness i = [] ∧ ∀ redeem rest,
      eval flags .base (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0
        (S 0).1 [] = .ok (redeem :: rest) → witnessProgram? redeem = none)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ w.spare)
    (h : Called ((redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248)).script S
      (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (pl.vm + 392) 8 = 0) (limit : readLE s.mem (pl.vm + 144) 8 = 2) :
    Served p lib (Returned
      (redeemJob p H flags ⟨coins.map Coin.output, i, tx⟩ pl S F (need + 248)) w link
      (scriptCheck flags coins i tx = true) s) s := by
  have facts : RedeemInputs p ⟨coins.map Coin.output, i, tx⟩ pl S w.I s.mem := h.ready.extra
  have lined := (facts.inputs.entry 0 (by omega)).lined
  have parsed (k : Nat) (lt : k < 2) : Spend.Parses (S k).1 := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact Spend.parses_of_isPushOnly push
    · exact Spend.parses_of_scriptHash lock
  exact execute_scriptHash (redeem_needs r grows facts.image.user two tap lined P more copy parsed
    size lock) (fun _ _ h => h.inputs.image.text (by simp [loopTexts])) fresh top rich h plain limit
    rfl ordered selected spent left right size push active legacy

end BtcLean.Impl.ISA.X86.Loop
