import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashNext
import BtcLean.Impl.ISA.X86.Chain.LegacySigOps
import BtcLean.Impl.ISA.X86.Chain.PayToScriptHash
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.HashNext

/-!
# One input in `GetP2SHSigOpCount` on x86-64

The function looks up the coin of the input. When the script of the coin is a
script hash, it adds the count of the script that the input carries.

Checked claims:

* `redeem_site`: the arguments of the count for the script of the input.
* `hashRound`: the loop returns the count, or it goes on with the next input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (InputAt ScriptAt SeenAt Since changes_frozen found_coin hashRoom
  hashTerm sumFirst sumFirst_next sumFirst_room taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F : List (Word × Nat)} {i : Nat} {m : Memory}

/-- The arguments of the count for a redeem script. -/
theorem redeem_site {w : Nat → Word} {a x : Word} {heap : Memory} {F' : List (Word × Nat)}
    {spent : Nat} {lock sig : List UInt8}
    (stack : Owned (reads p) (writes p) 16 (r 4 - 65640#64, 65640))
    (now : Viewing V fs r 65640 (r 6) utxos F m spent F' heap)
    (ret : readLE heap (r 4 - 96#64) 8 = x) (link : Canonical x) (df : Forward w)
    (w4 : w 4 = r 4 - 96#64) (w7 : w 7 = a) (w6 : w 6 = b)
    (seen : SeenAt (user p) (r 4 - 4424#64, 4328) a lock heap)
    (script : ScriptAt (user p) b sig heap) (small : sig.length ≤ largeLimit)
    (room : ∃ k, H.room heap (k + 2 * sig.length)) : RedeemSite p H w lock sig heap := by
  have below : r 4 - 96#64 - 4328#64 = r 4 - 4424#64 := by rw [BitVec.sub_sub]; rfl
  constructor
  case link => rwa [w4, ret]
  case df => exact df
  case stack => rw [w4, below]; region
  case top => rw [w4]; region
  case taken => rw [w4, below]; exact taken_part now.mine (by region)
  case lockAt => rwa [w4, w7, below]
  case sigAt => rwa [w6]
  case small => exact small
  case room => exact room

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem hashRound (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (access : AccessesCoins V lib fs m) (site : CostSite V r 65640 tx utxos coins F m)
    (plain : ¬tx.Coinbase) (lt : i < tx.body.inputs.val.length) (start : readLE m (r 7) 8 = b)
    (room : ∃ k, V.room (r 6) m (k + tx.sumOverInputs (hashRoom V) coins)) {t : State}
    (now : HashLoop V fs r b tx utxos coins F m i t) :
    Leads p lib t fun t =>
      HashBack V r f fs utxos F (tx.sumOverInputs (hashRoom V) coins)
        (tx.sumOverInputs hashTerm coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧ HashLoop V fs r b tx utxos coins F m (i + 1) t := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, regs, u2, u1, count, F', now⟩ := now
  dsimp only at at_ tls regs u2 u1 count now
  subst at_
  obtain rfl := tls.symm
  obtain ⟨coin, coinAt, lookup⟩ := found_coin site.found plain lt
  have stack := site.stack
  have few := sumFirst_room (f := hashRoom V) lt coinAt
  have record {out : Memory} (same : Frozen (user p) m out) :
      InputAt (user p) (b + BitVec.ofNat 64 (104 * i)) tx.body.inputs.val[i] out := by
    obtain ⟨-, s, first, -, -, rows⟩ := site.object.inputs
    obtain rfl : s = b := first.symm.trans start
    exact (rows.at lt).frozen same
  have ⟨u4, u13, u14, u15, u12, df⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := now.saved.code .getP2SHSigOpCount
  x_run code'
  rw [record_offset]
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 8)] heap mid ∧
    readLE mid (r 4 - 96#64) 8 = 4645500#64 ∧ readLE mid (r 4 - 76#64) 4 =
      zx (word (sumFirst hashTerm coins tx i))) ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, ret, count⟩
  replace now := now.below host stack stores (by region) (by region)
  clear stores code' regs
  have row := record now.same
  obtain ⟨shown, fixed⟩ := row.record.user
  refine now.lookup host access (o := tx.body.inputs.val[i].prevout) (by region) (by region) stack
    ret (by x_side) (by x_fact) (by x_fact) (by x_fact) ?_ ?_ room ?_ ?_
  · simp only [↓readPut]
    exact row.point
  · simp only [↓readPut]
    exact fun x hit => row.record.fixed x (Part.head (by decide) x hit)
  · have : V.cost ≤ hashRoom V tx.body.inputs.val[i].scriptSig.code.val coin
      (tx.inputWitness i) := Nat.le_add_right _ _
    omega
  intro q g out F'' q4 kept df still copy now shown'
  replace count : readLE out (r 4 - 76#64) 4 =
    zx (word (sumFirst hashTerm coins tx i)) := by x_fact
  have q13 : q 13 = r 7 := by x_fact
  have q14 : q 14 = r 6 := by x_fact
  have q15 : q 15 = 5675921253449092805#64 := by x_fact
  have q12 : q 12 = BitVec.ofNat 64 i := by x_fact
  have q5 : q 5 = BitVec.ofNat 64 (104 * i) := by x_fact
  clear row shown fixed kept copy still ret u13 u14 u15 u12 u1 u2 u4
  rw [lookup] at shown'
  obtain ⟨⟨z, inside, part'⟩, s, held, y, mem, part⟩ := id shown'
  generalize q0 : q 0 = a at held part'
  have object : Shown (reads p) 8 (a, 48) := held.object
  have value := held.value
  have field : Part (a + 8#64, 32) (a, 48) := by region
  have away {x : Word} {k : Nat} (low : Part (x, k) (r 4 - 65640#64, 65640)) :
      Apart (x, k) (a + 8#64, 32) ∧
        Apart (x, k) (s, coin.output.scriptPubKey.code.val.length) :=
    ⟨((now.away z inside).mono_right low).symm.mono_right (field.trans part'), ((now.away y
      mem).mono_right low).symm.mono_right part⟩
  have code' := now.saved.code .getP2SHSigOpCount
  x_run code'
  refine leads_branch (fun yes => absurd yes held.unspent) fun _ => ?_
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 8)] out mid ∧
    readLE mid (r 4 - 96#64) 8 = 4645522#64 ∧ readLE mid (r 4 - 76#64) 4 =
      zx (word (sumFirst hashTerm coins tx i))) ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, ret, count⟩
  have low : Part (r 4 - 96#64, 8) (r 4 - 65640#64, 65640) := by region
  have script := held.script.after (Since.changes (H := H) stores
    (by simpa using taken_part now.mine low)) (by simpa using (away low).1)
      (by simpa using (away low).2)
  replace now := now.below host stack stores low (by region)
  clear stores low code' value held shown'
  have code := now.saved.code
  have low : Part (r 4 - 120#64, 24) (r 4 - 65640#64, 65640) := by region
  have seen : SeenAt (user p) (r 4 - 120#64, 24) (a + 8#64)
    coin.output.scriptPubKey.code.val mid := script.seen (away low).1 (away low).2
  x_call (leads_isPayToScriptHash (bytes := coin.output.scriptPubKey.code.val) host
    (script := by
      simp only [↓readPut]
      rwa [show r 4 + 18446744073709551520#64 - 24#64 = r 4 - 120#64 by bv_omega])) with
        q' fin changes result
  rw [show r 4 + 18446744073709551496#64 = r 4 - 120#64 by bv_omega] at changes
  replace count : readLE fin (r 4 - 76#64) 4 =
    zx (word (sumFirst hashTerm coins tx i)) := by x_fact
  have script := script.after (Since.changes (H := H) changes
    (by simpa using taken_part now.mine low)) (by simpa using (away low).1)
      (by simpa using (away low).2)
  replace now := now.below host stack changes low (by region)
  clear changes seen ret code low
  have regs : HashRegs i r q' := by constructor <;> x_fact
  have q3 : q' 3 = a + 8#64 := by x_fact
  have q5' : q' 5 = BitVec.ofNat 64 (104 * i) := by x_fact
  have total := sumFirst_next (f := hashTerm) lt coinAt
  have cost := sumFirst_next (f := hashRoom V) lt coinAt
  have unit : hashRoom V tx.body.inputs.val[i].scriptSig.code.val coin (tx.inputWitness i) =
    V.cost + 2 * tx.body.inputs.val[i].scriptSig.code.val.length := rfl
  have roomAt := (now.room (k := 2 * tx.body.inputs.val[i].scriptSig.code.val.length) room
    (by omega)).imp fun _ => V.room_heap
  have begin_ := (site.object.inputs.header.first now.same 8 (by decide)).trans start
  obtain ⟨headerShown, headerFixed⟩ := site.object.inputs.header.user
  have code' := now.saved.code .getP2SHSigOpCount
  x_run code' 96
  rw [result]
  by_cases hash : isPayToScriptHash coin.output.scriptPubKey.code.val = true
  · rw [ite_eq_left hash]
    refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
    x_run code'
    refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 8)] fin mid ∧
      readLE mid (r 4 - 96#64) 8 = 4645542#64 ∧ readLE mid (r 4 - 76#64) 4 =
        zx (word (sumFirst hashTerm coins tx i))) ⟨by region, by x_fact, by x_fact⟩ ?_
    rintro mid ⟨stores, ret, count⟩
    have low : Part (r 4 - 96#64, 8) (r 4 - 65640#64, 65640) := by region
    have step := Since.changes (H := H) stores (by simpa using taken_part now.mine low)
    have script := script.after step (by simpa using (away low).1) (by simpa using (away low).2)
    replace roomAt := roomAt.imp fun _ all => step.room _ all
    replace now := now.below host stack stores low (by region)
    clear stores low step code' begin_
    have code := now.saved.code
    have callees := now.saved.callees
    have low : Part (r 4 - 4424#64, 4328) (r 4 - 65640#64, 65640) := by region
    have seen : SeenAt (user p) (r 4 - 4424#64, 4328) (a + 8#64)
      coin.output.scriptPubKey.code.val mid := script.seen (away low).1 (away low).2
    have row := record now.same
    refine leads_handed (leads_redeemSigOpCount host code callees cover
      (redeem_site stack now ret (by x_side) (by x_fact) (by x_fact) (by x_fact) (by x_fact) seen
        row.script (site.small _ (List.getElem_mem lt)) roomAt)) keep ?_
    rintro w g last w4 kept df - ⟨step, value⟩ same
    simp only [↓readPut] at step w4 ⊢
    rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by bv_omega] at step ⊢
    rw [show r 4 - 96#64 - 4328#64 = r 4 - 4424#64 by rw [BitVec.sub_sub]; rfl] at step
    rw [ret]
    have local_ : Part (r 4 - 76#64, 4) (r 4 - 65640#64, 65640) := by region
    have copy : Copy mid last (r 4 - 76#64) (r 4 - 76#64) 4 :=
      now.toWatching.copy step.plain local_ (by simpa using by region)
    replace count : readLE last (r 4 - 76#64) 4 =
      zx (word (sumFirst hashTerm coins tx i)) := by x_fact
    replace now := now.beside host step same (by simpa using ⟨low, by region⟩)
    have regs : HashRegs i r w := by
      obtain ⟨u4, u13, u14, u15, u12, _⟩ := regs
      constructor <;> x_fact
    clear step copy same seen script row kept callees headerShown headerFixed
    have code' := now.saved.code .getP2SHSigOpCount
    have w4 := regs.u4
    x_run code' 96
    refine leads_pause (known := fun mid => Changes [(r 4 - 76#64, 4)] last mid ∧
      readLE mid (r 4 - 76#64) 4 = zx (word (sumFirst hashTerm coins tx (i + 1))))
        ⟨by region, ?_⟩ ?_
    · rw [total, hashTerm, inputPayToScriptHashSigOps, ite_eq_left hash, ← zx_sum]
      x_fact
      simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq,
        BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide)]
    rintro mid ⟨stores, count⟩
    exact hashNext host site lt start regs count
      ((now.below host stack stores local_ (by region)).less (by omega))
  · rw [ite_eq_right hash]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    refine hashNext host site lt start ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact⟩ ?_ (now.less (by omega))
    rwa [total, hashTerm, inputPayToScriptHashSigOps, ite_eq_right hash, Nat.add_zero]

end BtcLean.Impl.ISA.X86.Chain
