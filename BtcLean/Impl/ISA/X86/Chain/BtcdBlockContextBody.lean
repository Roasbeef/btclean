import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextFinal
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextHeight
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextWitness

/-!
  # The rules behind the header in btcd's checkBlockContext on x86-64

  Checked claims:
  * `leads_contextBody`: with a time for the lock times, the function checks `BodyContext`.
  * `leads_contextTime`: the function takes the median time if the first deployment is active,
    and otherwise the time of the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt DeploymentView Given NetworkAt NewCaches VersionsAt epoch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {D : DeploymentView} {old : List (Word × Nat)}
  {c : SanityCall} {e csv segwit : Nat} {b : BtcLean.Block} {p : PowParams}
  {v : HeaderVersionParams} {h' : BlockHeader} {l : List BlockHeader} {f : Flags} {fs : Word}

/-- This pays for the last parts of the function. -/
def contextRestCost (G : Program) (D : DeploymentView) (txs : List Tx) : Nat :=
  11 * G.fee + 34 + (witnessCost G txs + (3 * G.fee + D.cost))

/-- It pays for the error that prints an id. -/
private theorem idCost_le {txs : List Tx} {tx : Tx} (mem : tx ∈ txs) :
    idCost G tx + 2 * G.fee ≤ contextRestCost G D txs + e := by
  have := idsCost_mem (G := G) mem
  rw [contextRestCost, witnessCost, calcCost, storeCost]
  omega

set_option maxRecDepth 65536 in
/-- The registers RSI and RDI have the time at `0x7cb78e`. -/
theorem leads_contextBody (libs : BlockContextLibs G S)
    (state : DeploymentOn G S D (c.u 0) (c.u 1) 3#64 (segwit ≤ l.length + 1))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.u 3) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.u 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) (net : NetworkAt G.base S (c.u 0) p)
    (unsigned : Unsigned G S (c.u 0))
    (versions : VersionsAt S (readLE S.start (c.u 0 + 48#64) 8) v)
    (new : v.bip34Height ≤ l.length + 1 → 2 ≤ b.header.signedVersion)
    (list : ChainAt G.base S (c.u 1) (h' :: l)) {time : Nat} (soon : time < 2 ^ 62)
    {more : List (Word × Nat)} {r : Nat → Word} {g : Flags} {m : Memory}
    (st : BlockContextState G S D old c more (contextRestCost G D c.txs + e) r m)
    (at6 : r 6 = 0#64)
    (at2 : r 2 = BitVec.ofNat 64 (time + epoch)) :
    Leads G.p G.lib ⟨0x7cb797#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (ContextBodyVerdict G D old c
          (BodyContext b (l.length + 1) time v.bip34Height segwit))) := by
  context_open room st
  have shown : Shown (reads G.p) 8 _ := list.1.shown
  have own := list.1.own
  have height := list.1.height
  have low := list.1.low
  xgo_run
  xgo_stock leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  xgo_run 339
  have next : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l.length) + 1#32) =
      BitVec.ofNat 64 (l.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [next] at work header context points time_ code witness merkle sizes ⊢
  have whole : BodyContext b (l.length + 1) time v.bip34Height segwit ↔
      (∀ tx ∈ c.txs, FinalAt tx (l.length + 1) time) ∧
        (v.bip34Height ≤ l.length + 1 →
          coinbaseHeightPrefix (l.length + 1) <+: b.firstScriptSig) ∧
        WitnessPart b (l.length + 1) segwit := by
    rw [same]
    exact bodyContext_parts
  have few := box.count.small
  have bound := count_le_size b
  have fail (no : ¬BodyContext b (l.length + 1) time v.bip34Height segwit) {q : Nat → Word}
      {heap : Memory} (bad : ContextRefused G D old c q heap) :
      ContextBodyVerdict G D old c (BodyContext b (l.length + 1) time v.bip34Height segwit) q
        heap :=
    ⟨.no no bad.1, fun yes => absurd yes no, bad.2⟩
  refine leads_contextFinal (D := D) (old := old) (a := S.data (c.u 3 + 72#64))
    (e := contextRestCost G D c.txs + e)
    (height := l.length + 1) (time := time) (more := more) (f := f) (i := 0) libs room
    (same ▸ box.txs) (same ▸ at_bs) (same ▸ few) (fun tx mem => ?_) (fun tx mem => idCost_le mem)
    low soon (Nat.zero_le _) ⟨by xcontext_state, by xtx_fact, ?_, ?_, by xtx_fact, by xtx_fact,
      by xtx_fact, by xtx_fact, by xtx_fact, ?_⟩ (by simp) (fun no q g heap error => ?_)
    fun final q g heap st level at1 => ?_
  · have := tx_size_le (same ▸ mem)
    have := b.strippedSize_le_size
    omega
  · rw [same]
    xtx_fact
  · simp only [readMemory]
    rw [BitVec.ushiftRight_zero, narrow_ofNat, wide_small (by omega)]
  · rw [same]
    xtx_fact
  · exact error.mono fun s back => back.imp fun q heap table =>
      fail (fun all => no (whole.mp all).1) table
  refine leads_contextHeight (D := D) (old := old)
    (e := witnessCost G c.txs + (3 * G.fee + D.cost) + e) (p := p) (more := more)
    (v := v) libs room box net versions low new txs base
    (st.cheaper (by rw [contextRestCost]; omega)) level at1
    (fun no s back => back.imp fun q heap table => fail (fun all => no (whole.mp all).2.1) table)
    fun height q g heap st at0 => ?_
  refine (leads_contextWitness libs state room box same at_bs size txs base null net unsigned
    st at0).mono
    fun s back => back.imp fun q heap ⟨verdict, new⟩ => ?_
  have rest : BodyContext b (l.length + 1) time v.bip34Height segwit ↔
      WitnessPart b (l.length + 1) segwit :=
    whole.trans ⟨fun all => all.2.2, fun last => ⟨final, height, last⟩⟩
  rw [ContextBodyVerdict, rest]
  exact ⟨verdict, new⟩

set_option maxRecDepth 65536 in
/-- The function asks for the first deployment at `0x7cb73a`. -/
theorem leads_contextTime (libs : BlockContextLibs G S)
    (state : DeploymentOn G S D (c.u 0) (c.u 1) 2#64 (csv ≤ l.length + 1))
    (state' : DeploymentOn G S D (c.u 0) (c.u 1) 3#64 (segwit ≤ l.length + 1))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.u 3) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.u 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) (net : NetworkAt G.base S (c.u 0) p)
    (unsigned : Unsigned G S (c.u 0))
    (versions : VersionsAt S (readLE S.start (c.u 0 + 48#64) 8) v)
    (new : v.bip34Height ≤ l.length + 1 → 2 ≤ b.header.signedVersion)
    (list : ChainAt G.base S (c.u 1) (h' :: l)) {more : List (Word × Nat)} {r : Nat → Word}
    {g : Flags} {m : Memory}
    (st : BlockContextState G S D old c more
      (3 * G.fee + 176 + D.cost + (contextRestCost G D c.txs + e)) r m) :
    Leads G.p G.lib ⟨0x7cb745#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (ContextBodyVerdict G D old c (BodyContext b (l.length + 1)
          (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
            v.bip34Height segwit))) := by
  have body {time : Nat} (soon : time < 2 ^ 62) {e : Nat} {more : List (Word × Nat)}
      {r : Nat → Word} {g : Flags} {m : Memory}
      (st : BlockContextState G S D old c more (contextRestCost G D c.txs + e) r m) :=
    leads_contextBody (p := p) (v := v) (f := f) (fs := fs) (g := g) libs state' room box same
      at_bs size txs base null net unsigned versions new list soon st
  context_open room st
  have shown : Shown (reads G.p) 8 _ := box.msg.header.shown
  have own := box.msg.header.own
  have nanos := box.msg.header.nanos
  have seconds := box.msg.header.time
  xgo_run
  xgo_ask state with q heap ⟨fine, active⟩
  xgo_run
  by_cases on : csv ≤ l.length + 1
  · rw [ite_eq_left (active.mpr on), ite_eq_left on]
    xgo_run
    xgo_stock leads_medianTime (h := h') (l := l) libs.witness.rt libs.witness.sort header
      libs.witness.types libs.tables libs.globals with q heap ⟨wall, ext, loc⟩
    · exact ⟨list, (ite_eq_right (by cases ·)).symm⟩
    have middle : medianTimePast (h' :: l) < 2 ^ 32 := by
      obtain ⟨x, -, eq⟩ := medianTimePast_mem (previous := h' :: l) (by simp)
      exact eq ▸ x.time.toNat_lt
    xgo_run 215
    exact body (by omega) (e := e) (more := more) (by xcontext_state) (by xtx_fact) (by xtx_fact)
  · rw [ite_eq_right (active.not.mpr on), ite_eq_right on]
    have := b.header.time.toNat_lt
    exact body (by omega) (e := 3 * G.fee + 176 + e) (more := more) (by xcontext_state)
      (by xtx_fact) (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain
