import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Source
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptBytes
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptLoop
import BtcLean.Impl.ISA.RV64.Chain.Scripts.RunsCheck
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
# The end of the object for a script check

The object already has the amount, the size of the script and the place of the script. The function
copies the bytes of the script. It then stores the other fields and calls the check.

Checked claims:

* `leads_scriptObject`: the check gets the object of input `i`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u q : Nat → Word} {cell b d src : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {coin : Coin} {F : List (Word × Nat)}
  {m entry mm mid : Memory} {i : Nat} {cost : Nat → Nat} {outs : List (List UInt8 × Word)}

/-- The flags as the program stores them. -/
abbrev flagWord (flags : Flags) : Word :=
  BitVec.setWidth 64 (BitVec.setWidth 32 (flagArgument flags))

/-- The two halves of the word with the index and the flags. -/
private theorem halves (x y : Word) (small : x.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x ||| (y <<< 32))) = x ∧
      (x ||| (y <<< 32)) >>> 32 = BitVec.setWidth 64 (BitVec.setWidth 32 y) := by
  have : x < 0x100000000#64 := by
    rw [BitVec.lt_def]
    exact small
  constructor <;> bv_decide

/-- A word of 32 bits has no higher bits. -/
private theorem again (x : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x))) =
      BitVec.setWidth 64 (BitVec.setWidth 32 x) := by
  bv_decide

/-- The script in the object for input `i`. A short script lies in the object at `d`. A long one
has a new block. -/
def Copied (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (mm heap : Memory) (d : Word)
    (n : Nat) : Prop :=
  n ≤ 28 ∧ d = r 2 - 376#64 ∨ 28 < n ∧ readLE heap (r 2 - 376#64) 8 = d ∧
    Owned p.readable p.writable 1 (d, n) ∧ H.block heap d n ∧ Unused H mm (d, n) ∧ d ≠ 0#64

/-- The state at the call of the check of input `i`. -/
structure ScriptCall (p : Permissions) (lib : Library) (H : Heap (Data p)) (K : ScriptCaches p H)
    (cell : Word) (r : Nat → Word) (flags : Flags) (tx : Tx) (coins : List Coin) (coin : Coin)
    (b : Word) (outs : List (List UInt8 × Word)) (i : Nat) (u : Nat → Word) (mm : Memory)
    (d : Word) (out : State) : Prop where
  /-- The call goes to the check. -/
  pc : out.pc = coreRV64ScriptCheckBase
  /-- The return address. -/
  ra : out.regs 1 = coreRV64CheckInputScriptsBase + 874#64
  /-- The object. -/
  a0 : out.regs 10 = r 2 - 384#64
  /-- The stack pointer. -/
  sp : out.regs 2 = r 2 - 752#64
  /-- The registers of the loop. -/
  regs : Keeps [3, 4, 9, 18, 19, 20, 22, 23, 25, 26] out.regs u
  /-- The call meets its contract. -/
  site : ScriptCheckSite p lib H K flags cell out.regs tx coins i coin (r 16) b d outs out.mem
  /-- The copy of the script. -/
  copied : Copied p H r mm out.mem d coin.output.scriptPubKey.code.val.length
  /-- The mask of the number of inputs. -/
  mask : readLE out.mem (r 2 - 712#64) 8 = 0x0fffffffffffffff#64
  /-- The address of the object. -/
  check : readLE out.mem (r 2 - 728#64) 8 = r 2 - 384#64
  /-- The key of the transaction. -/
  key : Copy mm out.mem (r 2 - 608#64) (r 2 - 608#64) 32
  /-- The frame. -/
  saved : ScriptSaved p lib cell r flags out.mem
  /-- The read-only memory. -/
  same : Frozen p mm out.mem
  /-- The changes and the cost. -/
  since : Since H [] [scriptStack r] 1 mm out.mem

set_option maxRecDepth 65536 in
/-- With the amount, the size and the place of the script in the object, the function copies the
script, fills the other fields and calls the check. -/
theorem leads_scriptObject (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (run : ScriptRun p H K r tx coins b outs m entry)
    (loop : ScriptLoop p lib H K cell r flags tx coins b cost entry i u mm)
    (input : coins[i]? = some coin)
    (since : Since H [] [scriptStack r] 1 mm mid) (same : Frozen p mm mid)
    (saved : ScriptSaved p lib cell r flags mid)
    (mask : readLE mid (r 2 - 712#64) 8 = 0x0fffffffffffffff#64)
    (check : readLE mid (r 2 - 728#64) 8 = r 2 - 384#64)
    (key : Copy mm mid (r 2 - 608#64) (r 2 - 608#64) 32)
    (value : readLE mid (r 2 - 384#64) 8 = coin.output.value.toBitVec)
    (size : readLE mid (r 2 - 348#64) 4 = BitVec.ofNat 64
      (if coin.output.scriptPubKey.code.val.length ≤ 28 then
        coin.output.scriptPubKey.code.val.length
      else coin.output.scriptPubKey.code.val.length + 29))
    (copied : Copied p H r mm mid d coin.output.scriptPubKey.code.val.length)
    (short : coin.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (wrap : d.toNat + coin.output.scriptPubKey.code.val.length < 2 ^ 64)
    (taken : H.Owned mid d coin.output.scriptPubKey.code.val.length)
    (source : Shown p.readable 1 (src, coin.output.scriptPubKey.code.val.length))
    (text : Spells src coin.output.scriptPubKey.code.val mid)
    (gap : Apart (d, coin.output.scriptPubKey.code.val.length)
      (src, coin.output.scriptPubKey.code.val.length))
    (q2 : q 2 = r 2 - 752#64) (q10 : q 10 = d)
    (q12 : q 12 = BitVec.ofNat 64 i ||| (flagWord flags <<< 32))
    (q14 : q 14 = src + BitVec.ofNat 64 coin.output.scriptPubKey.code.val.length)
    (q15 : q 15 = src) (kept : Keeps [3, 4, 9, 18, 19, 20, 22, 23, 25, 26] q u) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 652#64, q, mid⟩
      (ScriptCall p lib H K cell r flags tx coins coin b outs i u mm d) := by
  have stack := site.stack
  have code := saved.code .checkInputScripts
  have keep := saved.host.keep
  have inStack : Owned p.readable p.writable 8 (r 2 - 384#64, 80) := by region
  have stackEntry : H.Owned entry (scriptStack r).1 (scriptStack r).2 :=
    run.taken _ (.tail _ List.mem_cons_self)
  have stackMm : H.Owned mm (r 2 - 1048576#64) 1048592 := loop.since.owned stackEntry
  have stackMid := since.owned stackMm
  have part (a : Word) (n : Nat) (h : Part (a, n) (scriptStack r)) : H.Owned mid a n :=
    taken_part stackMid h
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := short
  -- The script is apart from the object, apart from its own place.
  have away (o k : Nat) (fit : o + k ≤ 80) (other : o + k ≤ 8 ∨ 36 ≤ o) :
      Apart (d, coin.output.scriptPubKey.code.val.length)
        (r 2 - 384#64 + BitVec.ofNat 64 o, k) := by
    rcases copied with ⟨le, rfl⟩ | ⟨-, -, -, -, fresh, -⟩
    · rw [show r 2 - 376#64 = r 2 - 384#64 + BitVec.ofNat 64 8 by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      rcases other with low | high
      · exact slice_apart (a := r 2 - 384#64) (o := o) (k := k) (q := 8) (by omega) (by omega)
      · exact (slice_apart (a := r 2 - 384#64) (o := 8)
          (k := coin.output.scriptPubKey.code.val.length) (q := o) (j := k) (by omega)
          (by omega)).symm
    · exact fresh.apart (taken_part stackMm (by
        have : Part (r 2 - 384#64, 80) (scriptStack r) := by region
        exact (part_slice fit).trans this))
  have code' := code
  refine (leads_scriptBytes (saved.code) source text gap (by
      rcases copied with ⟨le, rfl⟩ | ⟨-, -, own, -⟩
      · rw [show r 2 - 376#64 = r 2 - 384#64 + BitVec.ofNat 64 8 by
          rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
        exact owned_slice inStack (by omega)
      · exact own) wrap (by omega) q15 q10 q14).bind fun t back => ?_
  obtain ⟨pc, w, heap⟩ := t
  obtain ⟨at_, changed, spells, regs⟩ := back
  dsimp only at at_ changed spells regs
  subst at_
  have w2 : w 2 = r 2 - 752#64 := (regs 2 (by decide)).trans q2
  have w12 : w 12 = BitVec.ofNat 64 i ||| (flagWord flags <<< 32) :=
    (regs 12 (by decide)).trans q12
  have w18 : w 18 = 0#64 := (regs 18 (by decide)).trans ((kept 18 (by decide)).trans loop.u18)
  have w19 : w 19 = r 10 := (regs 19 (by decide)).trans ((kept 19 (by decide)).trans loop.u19)
  have w22 : w 22 = r 16 := (regs 22 (by decide)).trans ((kept 22 (by decide)).trans loop.u22)
  have w23 : w 23 = r 14 := (regs 23 (by decide)).trans ((kept 23 (by decide)).trans loop.u23)
  have w26 : w 26 = K.place + 200#64 :=
    (regs 26 (by decide)).trans ((kept 26 (by decide)).trans loop.u26)
  have wkept : Keeps [3, 4, 9, 18, 19, 20, 22, 23, 25, 26] w u := fun k mem =>
    (regs k (by revert k; decide)).trans (kept k mem)
  have toHeap : Since H [] [(d, coin.output.scriptPubKey.code.val.length)] 0 mid heap :=
    Since.changes changed (List.forall_mem_singleton.mpr taken)
  have copyHeap {x : Word} {k : Nat}
      (clear : Apart (d, coin.output.scriptPubKey.code.val.length) (x, k)) :
      Copy mid heap x x k := changes_copy changed (List.forall_mem_singleton.mpr clear)
  have frozenHeap : Frozen p mid heap := changes_frozen (p := p) changed
    (List.forall_mem_singleton.mpr (by
      rcases copied with ⟨le, rfl⟩ | ⟨-, -, own, -⟩
      · rw [show r 2 - 376#64 = r 2 - 384#64 + BitVec.ofNat 64 8 by
          rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
        exact inStack.write.field 8 _ (by omega)
      · exact own.write))
  have slot (o k : Nat) (fit : o + k ≤ 80) (other : o + k ≤ 8 ∨ 36 ≤ o) :
      readLE heap (r 2 - 384#64 + BitVec.ofNat 64 o) k =
        readLE mid (r 2 - 384#64 + BitVec.ofNat 64 o) k :=
    read_copied (copyHeap (away o k fit other))
  have frame (x : Word) (k : Nat) (upper : Part (x, k) (r 2 - 736#64, 352)) :
      Copy mid heap x x k := by
    refine copyHeap ?_
    rcases copied with ⟨le, rfl⟩ | ⟨-, -, -, -, fresh, -⟩
    · exact (show Apart (r 2 - 376#64, 28) (r 2 - 736#64, 352) by region).mono
        (.head le) |>.mono_right upper
    · exact fresh.apart (taken_part stackMm (upper.trans (by region)))
  have high (x : Word) (k : Nat) (upper : Part (x, k) (r 2 - 120#64, 120)) :
      Copy mid heap x x k := by
    refine copyHeap ?_
    rcases copied with ⟨le, rfl⟩ | ⟨-, -, -, -, fresh, -⟩
    · exact (show Apart (r 2 - 376#64, 28) (r 2 - 120#64, 120) by region).mono
        (.head le) |>.mono_right upper
    · exact fresh.apart (taken_part stackMm (upper.trans (by region)))
  have savedHeap : ScriptSaved p lib cell r flags heap :=
    saved.copied frozenHeap (frame (r 2 - 736#64) 8 (by region))
      (frame (r 2 - 720#64) 8 (by region)) (frame (r 2 - 704#64) 8 (by region))
      (frame (r 2 - 644#64) 4 (by region)) (high (r 2 - 120#64) 120 (by region))
  have maskHeap : readLE heap (r 2 - 712#64) 8 = 0x0fffffffffffffff#64 :=
    (read_copied (frame (r 2 - 712#64) 8 (by region))).trans mask
  have checkHeap : readLE heap (r 2 - 728#64) 8 = r 2 - 384#64 :=
    (read_copied (frame (r 2 - 728#64) 8 (by region))).trans check
  have valueHeap : readLE heap (r 2 - 384#64) 8 = coin.output.value.toBitVec := by
    have := slot 0 8 (by decide) (.inl (by decide))
    simp only [BitVec.add_zero] at this
    exact this.trans value
  have at36 : r 2 - 348#64 = r 2 - 384#64 + BitVec.ofNat 64 36 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have sizeHeap : readLE heap (r 2 - 348#64) 4 = BitVec.ofNat 64
      (if coin.output.scriptPubKey.code.val.length ≤ 28 then
        coin.output.scriptPubKey.code.val.length
      else coin.output.scriptPubKey.code.val.length + 29) := by
    rw [at36, slot 36 4 (by decide) (.inr (by decide)), ← at36]
    exact size
  have upToHeap : Since H [] [scriptStack r] (1 + 0) mm heap := by
    refine since.trans toHeap (by simp) (List.forall_mem_singleton.mpr ?_)
    rcases copied with ⟨le, rfl⟩ | ⟨-, -, -, -, fresh, -⟩
    · exact .inl ⟨_, .head _, (show Part (r 2 - 376#64, 28) (scriptStack r) by region) |>
        Part.trans (.head le)⟩
    · exact .inr fresh
  have framed : Frozen p mm heap := same.trans frozenHeap
  have keyHeap : Copy mm heap (r 2 - 608#64) (r 2 - 608#64) 32 := fun o lt =>
    (frame (r 2 - 608#64) 32 (by region) o lt).trans (key o lt)
  have before := fun _ : Unit => (And.intro framed (And.intro upToHeap (And.intro savedHeap
    (And.intro maskHeap (And.intro checkHeap (And.intro valueHeap
      (And.intro sizeHeap (And.intro keyHeap spells))))))))
  have codeHeap := savedHeap.code .checkInputScripts
  have u19 := loop.u19
  have u22 := loop.u22
  have u23 := loop.u23
  have u26 := loop.u26
  rv_run codeHeap 696
  have index : i < 2 ^ 32 := by
    have := (List.getElem?_eq_some_iff.mp input).1
    have many := site.fit.many
    rw [← run.count] at many
    unfold largeLimit at many
    omega
  have low : (BitVec.ofNat 64 i).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact index
  refine leads_pause (known := fun next => Changes [(r 2 - 344#64, 40)] heap next ∧
    readLE next (r 2 - 344#64) 8 = r 10 ∧ readLE next (r 2 - 336#64) 4 = BitVec.ofNat 64 i ∧
    readLE next (r 2 - 332#64) 4 = flagWord flags ∧
    readLE next (r 2 - 328#64) 1 = BitVec.setWidth 64 (BitVec.setWidth 8 (r 14)) ∧
    readLE next (r 2 - 324#64) 4 = 1#64 ∧ readLE next (r 2 - 320#64) 8 = r 16 ∧
    readLE next (r 2 - 312#64) 8 = K.place + 200#64)
    ⟨by region, by rv_fact, by rv_fact; try exact (halves _ _ low).1,
      by rv_fact; try (rw [(halves _ _ low).2]; exact again _),
      by rv_fact; try rw [BitVec.ushiftRight_zero], by rv_fact; try rfl,
      by rv_fact, by rv_fact⟩ ?_
  rintro next ⟨stores, tx_, index_, flags_, store_, error_, data_, signatures_⟩
  have header : Span p.writable (r 2 - 344#64) 40 :=
    span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
  have frozenNext : Frozen p heap next :=
    changes_frozen (p := p) stores (List.forall_mem_singleton.mpr header)
  obtain ⟨framedH, upToH, savedH, maskH, checkH, valueH, sizeH, keyH, spellsH⟩ := before ()
  have storedSince : Since H [] [(r 2 - 344#64, 40)] 0 heap next :=
    Since.changes stores (List.forall_mem_singleton.mpr
      (taken_part (upToH.owned stackMm) (show Part (r 2 - 344#64, 40)
        (r 2 - 1048576#64, 1048592) by region)))
  have all : Since H [] [scriptStack r] 1 mm next := by
    have := upToH.trans storedSince (by simp) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, show Part (r 2 - 344#64, 40) (scriptStack r) by region⟩))
    simpa using this
  have frozenAll : Frozen p mm next := framedH.trans frozenNext
  have kept' (x : Word) (k : Nat) (clear : Apart (r 2 - 344#64, 40) (x, k)) :
      Copy heap next x x k := changes_copy stores (List.forall_mem_singleton.mpr clear)
  have savedNext : ScriptSaved p lib cell r flags next :=
    savedH.copied frozenNext (kept' (r 2 - 736#64) 8 (by region))
      (kept' (r 2 - 720#64) 8 (by region)) (kept' (r 2 - 704#64) 8 (by region))
      (kept' (r 2 - 644#64) 4 (by region)) (kept' (r 2 - 120#64) 120 (by region))
  have maskNext : readLE next (r 2 - 712#64) 8 = 0x0fffffffffffffff#64 :=
    (read_copied (kept' (r 2 - 712#64) 8 (by region))).trans maskH
  have checkNext : readLE next (r 2 - 728#64) 8 = r 2 - 384#64 :=
    (read_copied (kept' (r 2 - 728#64) 8 (by region))).trans checkH
  have keyNext : Copy mm next (r 2 - 608#64) (r 2 - 608#64) 32 := fun o lt =>
    (kept' (r 2 - 608#64) 32 (by region) o lt).trans (keyH o lt)
  have valueNext : readLE next (r 2 - 384#64) 8 = coin.output.value.toBitVec :=
    (read_copied (kept' (r 2 - 384#64) 8 (by region))).trans valueH
  have sizeNext := (read_copied (kept' (r 2 - 348#64) 4 (by region))).trans sizeH
  have scriptOff : Apart (r 2 - 344#64, 40) (d, coin.output.scriptPubKey.code.val.length) := by
    have := (away 40 40 (by decide) (.inr (by decide))).symm
    rwa [show r 2 - 384#64 + BitVec.ofNat 64 40 = r 2 - 344#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at this
  have textNext : Spells d coin.output.scriptPubKey.code.val next :=
    spellsH.copied (kept' d _ scriptOff)
  have code' := savedNext.code .checkInputScripts
  rv_run code' 870
  rw [ite_eq_left loop.u18]
  rv_run code' 870
  rv_run code'
  have stackNext : H.Owned next (r 2 - 1048576#64) 1048592 := all.owned stackMm
  have since' : Since H [] (runRanges K r) (scriptCost cost i + 1) entry next :=
    loop.since.trans (all.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)) (by simp)
      (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  have kKept : ∀ k ∈ K.ranges, Copy mm next k.1 k.1 k.2 := fun k mem =>
    all.copy (loop.since.owned (run.taken k (.tail _ (.tail _ mem))))
      (List.forall_mem_singleton.mpr (site.gaps k mem).1.symm)
  have copiedNext : Copied p H r mm next d coin.output.scriptPubKey.code.val.length := by
    rcases copied with low | ⟨long, ptr, own, block, fresh, nonzero⟩
    · exact .inl low
    · refine .inr ⟨long, ?_, own, ?_, fresh, nonzero⟩
      · have keep : Copy mid next (r 2 - 376#64) (r 2 - 376#64) 8 := fun j lt =>
          (kept' (r 2 - 376#64) 8 (by region) j lt).trans
            (copyHeap (fresh.apart (taken_part stackMm
              (show Part (r 2 - 376#64, 8) (r 2 - 1048576#64, 1048592) by region))) j lt)
        exact (read_copied keep).trans ptr
      · have one := (Heap.same (H := H) changed
          (List.forall_mem_singleton.mpr taken)).2.1
        have two := (Heap.same (H := H) stores (List.forall_mem_singleton.mpr
          (taken_part (upToH.owned stackMm) (show Part (r 2 - 344#64, 40)
            (r 2 - 1048576#64, 1048592) by region)))).2.1
        rw [two, one]
        exact block
  have script : TempScript p H (r 2 - 384#64 + 8#64) coin.output.scriptPubKey.code.val d next := by
    have at8 : r 2 - 384#64 + 8#64 = r 2 - 376#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    refine
      { size := by
          rw [at8, show r 2 - 376#64 + 28#64 = r 2 - 348#64 by
            rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
          exact sizeNext
        place := by
          rw [at8]
          rcases copiedNext with low | ⟨long, ptr, own, block, -, -⟩
          · exact .inl low
          · exact .inr ⟨long, ptr, own, block⟩
        wrap := wrap
        same := textNext }
  have option : readLE next (r 2 - 328#64) 1 = 0#64 ∨ readLE next (r 2 - 328#64) 1 = 1#64 := by
    rw [store_]
    rcases site.option.1 with h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl
  have object : TxAt p (r 10) tx next :=
    site.object.frozen ((run.same.trans loop.same).trans frozenAll)
  refine .done
    { pc := rfl
      ra := rfl
      a0 := by dsimp only; rv_fact
      sp := by dsimp only; rv_fact
      regs := by
        have step : Keeps [3, 4, 9, 18, 19, 20, 22, 23, 25, 26]
            (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put w 15 1#64) 10
              (r 2 + 18446744073709551232#64)) 1 2949380#64) w := by rv_keeps
        exact fun k mem => (step k mem).trans (wkept k mem)
      site := ?_
      copied := copiedNext
      mask := maskNext
      check := checkNext
      key := keyNext
      saved := savedNext
      same := frozenAll
      since := all }
  generalize hr : Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put w 15 1#64) 10
    (r 2 + 18446744073709551232#64)) 1 2949380#64 = rc
  have r1 : rc 1 = 2949380#64 := by rw [← hr]; rfl
  have r2 : rc 2 = r 2 - 752#64 := by rw [← hr]; exact w2
  have r10 : rc 10 = r 2 - 384#64 := by
    rw [← hr, BitVec.sub_eq_add_neg]; rfl
  have shift (y z : Word) (h : -384#64 + y = -z) : rc 10 + y = r 2 - z := by
    rw [r10, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, h]
  have low : Part (r 2 - 752#64 - 786432#64, 786432) (r 2 - 1048576#64, 1048592) := by region
  have obj : Part (r 2 - 384#64, 80) (r 2 - 1048576#64, 1048592) := by region
  refine
    { host := savedNext.host
      link := by dsimp only; rw [r1]; decide
      stack := by dsimp only; rw [r2]; region
      stackTaken := by dsimp only; rw [r2]; exact taken_part stackNext low
      object := by dsimp only; rw [r10]; region
      objectTaken := by dsimp only; rw [r10]; exact taken_part stackNext obj
      input := input
      count := run.count
      transaction := by
        dsimp only
        rw [shift 40#64 344#64 (by decide), tx_]
        exact object
      fit := site.fit
      amount := by dsimp only; rw [r10]; exact valueNext
      script := by dsimp only; rw [r10]; exact script
      index := by dsimp only; rw [shift 48#64 336#64 (by decide)]; exact index_
      mask := by dsimp only; rw [shift 52#64 332#64 (by decide)]; exact flags_
      store := by dsimp only; rw [shift 56#64 328#64 (by decide)]; exact option
      signatures := by dsimp only; rw [shift 72#64 312#64 (by decide)]; exact signatures_
      error := by dsimp only; rw [shift 60#64 324#64 (by decide)]; exact error_
      stored := by dsimp only; rw [shift 64#64 320#64 (by decide)]; exact data_
      usable := site.data
      ready := run.ready_after since'
      caches := K.after loop.caches frozenAll kKept
      covers := site.covers
      apart := fun k mem => by
        dsimp only
        rw [r2]
        exact (site.gaps k mem).1.mono_right (show Part (r 2 - 752#64 - 786432#64, 786432)
          (scriptStack r) by region) }

end BtcLean.Impl.ISA.RV64.Chain
