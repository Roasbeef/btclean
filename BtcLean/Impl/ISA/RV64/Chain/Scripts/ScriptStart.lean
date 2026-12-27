import BtcLean.Impl.ISA.RV64.Chain.Scripts.PrevoutScan
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptRegs
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptSaved

/-!
# The prologue of `CheckInputScripts`

The function saves its registers and returns at once for a coinbase. The callers of this proof
pass a transaction that is not a coinbase, so the function goes on. It also tests that the vector
for checks by other threads is null.

Checked claims:

* `leads_scriptStart`: the function arrives in front of the script cache.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r : Nat → Word} {cell : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m : Memory}

private theorem signedMax (v : BitVec 32) (h : v.signExtend 64 = 18446744073709551615#64) :
    v = 4294967295#32 := by
  bv_decide

/-- The function is in front of the script cache. Only its frame has changed. -/
def AtCache (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (flags : Flags)
    (m : Memory) (out : State) : Prop :=
  out.pc = coreRV64CheckInputScriptsBase + 162#64 ∧ ScriptRegs r out.regs ∧
    Changes [(r 2 - 752#64, 752)] m out.mem ∧ ScriptSaved p lib cell r flags out.mem

set_option maxRecDepth 65536 in
/-- A call for a transaction that is not a coinbase arrives in front of the script cache. -/
theorem leads_scriptStart (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase, r, m⟩ (AtCache p lib cell r flags m) := by
  have stack := site.stack
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  obtain ⟨b, first, last, room, rows⟩ := site.object.inputs.rows
  have header := site.object.inputs.header.shown
  have mask := site.mask
  have alone := site.alone
  have code' := code .checkInputScripts
  have entry : Rows p (InputAt p) 104 b tx.body.inputs.val m ∧ True := ⟨rows, trivial⟩
  clear rows
  have vector (v : Word) : readLE (Btcd.RiscV.storeLE 8 m (r 2 + 18446744073709551576#64) v)
      (r 10 + 8#64) 8 = b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) := by
    have part : Part (r 2 + 18446744073709551576#64, 8) (r 2 - 752#64, 752) := by region
    have own : Owned p.readable p.writable 16 (r 2 - 752#64, 752) := by region
    have still := changes_frozen (p := p)
      (changes_store (w := 8) (m := m) (fun _ _ => rfl) part (.head _) v)
      (List.forall_mem_singleton.mpr (show Span p.writable (r 2 - 752#64) 752 from
        own.write))
    exact (site.object.inputs.header.field still 8 8 (by decide)).trans last
  rv_run code'
  rw [vector, BitVec.add_comm b, BitVec.add_sub_cancel]
  have small : 104 * tx.body.inputs.val.length < 2 ^ 63 := by omega
  refine leads_pause (known := fun mid => Changes [(r 2 - 752#64, 752)] m mid ∧
    ScriptSaved p lib cell r flags mid) ⟨by region, ?_⟩ ?_
  · constructor
    case mask =>
      refine Eq.trans ?_ (show BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (Spend.coreFlagWord flags) >>> 0)) = _ by
        unfold flagArgument
        bv_decide)
      rv_fact
    all_goals rv_fact
  rintro mid ⟨stores, saved⟩
  have still := changes_frozen (p := p) stores (List.forall_mem_singleton.mpr
    (show Span p.writable (r 2 - 752#64) 752 from
      (show Owned p.readable p.writable 16 (r 2 - 752#64, 752) by region).write))
  refine name_regs fun w regs' => ?_
  have wregs : ScriptRegs r w := by
    subst regs'
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  have w6 : w 6 = b := by subst regs'; rv_fact
  have w10 : w 10 = 104#64 := by subst regs'; rv_fact
  have w13 : w 13 = BitVec.ofNat 64 (104 * tx.body.inputs.val.length) := by subst regs'; rv_fact
  clear regs'
  have code2 := saved.code .checkInputScripts
  have finish : ∀ (u : Nat → Word), ScriptRegs r u →
      Leads p lib ⟨coreRV64CheckInputScriptsBase + 162#64, u, mid⟩
        (AtCache p lib cell r flags m) := fun u regs => .done ⟨rfl, regs, stores, saved⟩
  by_cases one : tx.body.inputs.val.length = 1
  swap
  · have other : ¬BitVec.ofNat 64 (104 * tx.body.inputs.val.length) = 104#64 := fun eq => by
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      change _ = 104 at this
      omega
    rw [ite_eq_right other]
    have u18 := wregs.u18
    rv_run code2 162
    exact .done ⟨rfl, wregs.after (by clear u18; rv_keeps), stores, saved⟩
  rw [ite_eq_left (by rw [one])]
  obtain ⟨x, single⟩ := List.length_eq_one_iff.mp one
  have original := entry.1
  rw [single] at original
  obtain ⟨input, -⟩ := original
  have record := input.record.shown
  have nonnull : x.prevout ≠ OutPoint.null := fun eq => site.plain (by
    unfold Tx.Coinbase
    rw [single]
    exact eq)
  have hashShown : Shown p.readable 1 (b, 32) := by region
  rv_run code2 1420
  refine (leads_prevoutScan (t := b) code2 hashShown 0 (by decide) (by rv_fact)
    (by rv_fact)).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨same, kept, ⟨at_, -⟩ | ⟨at_, zero⟩⟩
  · dsimp only at same kept at_
    subst same at_
    have regs : ScriptRegs r u :=
      wregs.after (keeps_after (fun j mem => kept j (by revert j; decide)) (by rv_keeps))
    have u18 := regs.u18
    clear kept
    rv_run code2 162
    rv_run code2 162
    exact .done ⟨rfl, regs.after (by clear u18; rv_keeps), stores, saved⟩
  · dsimp only at same kept at_ zero
    subst same at_
    have regs : ScriptRegs r u :=
      wregs.after (keeps_after (fun j mem => kept j (by revert j; decide)) (by rv_keeps))
    have u6 : u 6 = b := by
      rw [kept 6 (by decide)]
      rv_fact
    have zeros : x.prevout.txid.val = List.replicate 32 0 := by
      refine List.eq_replicate_iff.mpr ⟨x.prevout.txid.length_val, fun c mem => ?_⟩
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
      have small : i < 32 := by rwa [x.prevout.txid.length_val] at lt
      have one : heap (b + BitVec.ofNat 64 i) = x.prevout.txid.val[i].toBitVec :=
        (input.record.byte still (Nat.lt_of_lt_of_le small (by decide))).trans (input.txid i lt)
      exact UInt8.toBitVec_inj.mp (one.symm.trans (zero i (by omega) small))
    have other : x.prevout.vout ≠ 0xffffffff := fun eq => nonnull (by
      have txid : x.prevout.txid = 0 := Subtype.ext (zeros.trans (by decide))
      cases h : x.prevout
      simp_all [OutPoint.null])
    have number : readLE heap (b + 32#64) 4 = x.prevout.vout.toBitVec.setWidth 64 :=
      (input.record.field still 32 4 (by decide)).trans input.vout
    have w18 := wregs.u18
    have u18 := regs.u18
    clear kept
    rv_run code2
    have different : ¬BitVec.signExtend 64 x.prevout.vout.toBitVec = 18446744073709551615#64 :=
      fun eq => other (UInt32.toBitVec_inj.mp (signedMax _ eq))
    rw [ite_eq_right different]
    rv_run code2 162
    rv_run code2 162
    exact .done ⟨rfl, regs.after (by clear u18 w18; rv_keeps), stores, saved⟩

end BtcLean.Impl.ISA.RV64.Chain
