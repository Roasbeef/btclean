import BtcLean.Impl.ISA.RV64.Decode.ArenaAlloc
import BtcLean.Impl.ISA.RV64.Decode.Aside
import BtcLean.Impl.ISA.RV64.Decode.ReadVarInt
import BtcLean.Impl.ISA.RV64.Decode.ScriptRead

/-!
  # The function readScriptBuf of btcd on RV64

  The function reads a CompactSize and as many bytes. The bytes go into the
  script buffer.

  Checked claims:

  * `leads_readScript`: the result is that of `Parse.readBytes`.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- X10 has the length `n`. -/
private theorem leads_scriptAlloc (rt : Runtime G) (msg : MessageLibrary G) (gl : ReadGlobals G S)
    (tables : DecodeTables G S) (pools : ScriptPools G pool) (pg : PoolGlobals G S pool)
    {s : Arena} {n : Nat} {ts : List UInt8} {u : Nat → Word} {heap : Memory}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 48 + 64 + 152 + 176) (scriptCost G s))
    (full : ScriptError G S r m s (btcdRV64ReadScriptBase + 316#64))
    (state : ScriptState G S r m s u heap)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 72))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40)) (few : n ≤ 4000000)
    (buffer : BufferAt G S heap (r 11) ts) (most : s.used + ts.length ≤ arenaLimit)
    (u10 : u 10 = BitVec.ofNat 64 n)
    (table : readLE heap (r 2 + 8#64) 8 = bufferReaderTable)
    (slot : readLE heap (r 2 + 16#64) 8 = r 11) :
    Leads G.p G.lib ⟨btcdRV64ReadScriptBase + 304#64, u, heap⟩
      (Returned G ⟨btcdRV64ReadScriptBase, r, m⟩ (scriptRanges r s) (scriptCost G s)
        (ScriptOut G S m (r 11) (r 16) s (Parse.takeBytes n ts))) := by
  obtain ⟨now, code, jumps, arena, back, slot', name', length', top, thread'⟩ := state
  unfold scriptRanges at ready now
  unfold Arena.free at ready now
  have alloc := @leads_alloc G S
  unfold Arena.free at alloc
  have limit := arena.most
  unfold arenaLimit at most limit
  go_rest 176
  go_run
  have prior := now
  replace now := prior
  go_call alloc rt msg gl tables pools pg (s := s) (n := n) with q heap₁ got
  unfold Allocated at got
  by_cases fits : s.used + n ≤ arenaLimit
  · rw [ite_eq_left fits] at got
    obtain ⟨good, len, cap, t, step, fresh⟩ := got
    unfold Arena.free at fresh
    have paid := step.room
    have before := prior.room
    unfold scriptCost at before
    dsimp only at before
    have step' : ArenaStep G m heap₁ (r 16) s t (q 10) n (3 * G.fee) :=
      step.across prior.live (fun _ _ _ _ _ _ => id) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ => rfl) (by omega)
    have live := prior.live
    dsimp only at live
    replace now := now.credit (k' := climb G t.size + 5 * G.fee) (by
      unfold scriptCost
      dsimp only
      omega)
    go_run 536
    rcases step.place with ⟨same, place⟩ | ⟨c, i, new, more, start, size, off, at_, array, one, two⟩
    · have chunks : t.chunks = s.chunks := by rw [same]
      have table' : t.array = s.array := by rw [same]
      have room : t.room = s.room := by rw [same]
      have was := prior
      replace now := now
      go_new
      clear prior
      refine leads_scriptRead rt gl tables ?_ ready (k := climb G t.size + 5 * G.fee) (hs := [])
        (new := []) ?_ ?_ spill self (by omega) (by omega) step' (fun c no => ?_)
        (fresh_across fresh live fun _ _ => id) ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rv_fact
      · unfold readRanges scriptRanges Arena.free
        rw [table', room]
        exact now.less (by region) (by region) (by region) le_rfl le_rfl
      · exact ⟨nofun, nofun, nofun, nofun⟩
      · rw [chunks] at no
        simpa using congrArg List.length no
      all_goals try rw [table', room]
      · region
      · region
      · exact buffer.same (by region)
      all_goals rv_fact
    · have low : c.size = t.size := size.symm
      have fill : n ≤ c.size := by
        have := step'.at_.inside
        omega
      have data := new.data
      have box := new.box
      have five := new.apart
      have part₁ : Fresh G heap heap₁ [] (c.data, n) := data.part (by region)
      have part₂ : Fresh G heap heap₁ [] (c.data + BitVec.ofNat 64 n, c.size - n) :=
        data.part (by region)
      rw [at_] at step'
      have was := prior
      replace now := now
      clear fresh data
      go_new
      clear prior
      refine leads_scriptRead rt gl tables ?_ ready (k := climb G t.size + 5 * G.fee)
        (p := c.data) (hs := [(c.box, 24), (c.data + BitVec.ofNat 64 n, c.size - n)])
        (new := []) ?_ ?_ spill self (by omega) (by omega) step' (fun c' no => ?_)
        (fresh_across (part₁.more (List.nil_subset _)) live fun _ _ => id) ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rv_fact
      · unfold readRanges scriptRanges Arena.free
        exact now.less (by region) (by region) (by region) le_rfl le_rfl
      · unfold readRanges scriptRanges Arena.free
        have few' := new.at_.size_le
        have six : Apart (c.data, n) (c.data + BitVec.ofNat 64 n, c.size - n) :=
          split_apart _ (by omega)
        refine now.aside (by region) (by region) ?_
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨by region, by region⟩
      · have same : c = c' := by simpa using more.symm.trans no
        subst same
        simp
      · region
      · region
      · exact buffer.same (by region)
      all_goals rv_fact
  · rw [ite_eq_right fits] at got
    obtain ⟨bad, arena', paid⟩ := got
    go_run
    rw [ite_eq_right bad]
    unfold arenaLimit at fits
    have short : ¬n ≤ ts.length := by omega
    rw [Parse.takeBytes, ite_eq_right short]
    refine (full _ _ ⟨?_, ?_, ?_, arena', ?_, ?_, ?_, ?_, ?_, ?_⟩).mono fun _ h =>
      h.imp fun _ _ ⟨bad, step⟩ => ⟨bad, s, 0#64, 0, step, fresh_none _⟩
    · have room := prior.room
      exact now.credit (by dsimp only at room ⊢; omega)
    all_goals rv_fact

/-- The number in front of a script gives the length. The decoder in Lean
accepts no more bytes than there are. -/
theorem readBytes_small {bs ts : List UInt8} {x : UInt64}
    (found : CompactSize.decode bs = some (x, ts)) (less : ts.length ≤ 4000000) :
    Parse.readBytes bs = if x.toNat ≤ 4000000 then Parse.takeBytes x.toNat ts else none := by
  unfold Parse.readBytes Parse.readSize
  rw [found]
  by_cases small : x.toNat ≤ 4000000
  · rw [ite_eq_left small, Option.filter_some, ite_eq_left
      (decide_eq_true (small.trans (by decide)))]
    rfl
  · rw [ite_eq_right small]
    by_cases more : x.toNat ≤ Parse.sizeLimit
    · rw [Option.filter_some, ite_eq_left (by simpa using more)]
      exact ite_eq_right (by dsimp only; omega)
    · rw [Option.filter_some, ite_eq_right (by simpa using more)]
      rfl

set_option maxRecDepth 65536 in
/-- X11 has the reader, X16 has the script buffer, X17 and X8 have the name of the
field for the error message. -/
theorem leads_readScript (rt : Runtime G) (msg : MessageLibrary G) (lib : DecodeLibrary G)
    (gl : ReadGlobals G S) (tables : DecodeTables G S) (pools : ScriptPools G pool)
    (pg : PoolGlobals G S pool) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdDecodeRV64.image m) {s : Arena} {bs : List UInt8} {n : Nat}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 48 + 64 + 152 + 176) (scriptCost G s))
    (arena : ArenaAt G m (r 16) s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 72))
    (self : Owned G.p.readable G.p.writable 8 (r 11, 40))
    (dest : Owned G.p.readable G.p.writable 1 (r 13, 8)) (table : r 10 = bufferReaderTable)
    (len : r 14 = 8#64) (space : r 15 = 8#64)
    (name : Within S.I (r 17, n)) (shown : Shown G.p.readable 1 (r 17, n))
    (length : r 8 = BitVec.ofNat 64 n) (some : 0 < n) (few : n ≤ 4096)
    (buffer : BufferAt G S m (r 11) bs) (small : bs.length ≤ 4000000)
    (most : s.used + bs.length ≤ arenaLimit) :
    Leads G.p G.lib ⟨btcdRV64ReadScriptBase, r, m⟩
      (Returned G ⟨btcdRV64ReadScriptBase, r, m⟩ (scriptRanges r s) (scriptCost G s)
        (ScriptOut G S m (r 11) (r 16) s (Parse.readBytes bs))) := by
  have large := scriptError_large (s := s) rt lib tables ready spill name shown length some few
  have full := scriptError_full (s := s) rt lib tables ready spill name shown length some few
  have paid : scriptCost G s = climb G s.size + 8 * G.fee := rfl
  have rest {n : Nat} {ts : List UInt8} {u : Nat → Word} {heap : Memory} :=
    leads_scriptAlloc (n := n) (ts := ts) (u := u) (heap := heap) rt msg gl tables pools pg ready
      full
  unfold scriptRanges Arena.free at ready
  go_start 176
  go_run
  go_call leads_readVarInt (bs := bs) rt gl tables with q heap got
  · exact buffer.same (by region)
  obtain found | ⟨⟨x, ts⟩, found⟩ := Option.eq_none_or_eq_some (CompactSize.decode bs)
  · rw [found] at got
    have none : Parse.readBytes bs = none := by simp [Parse.readBytes, Parse.readSize, found]
    rw [none]
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    have paid' := now.room
    dsimp only at paid'
    exact ⟨by simp only [readPut]; exact got, s, 0#64, 0,
      .none (arena.same (by region) (by region)) (by omega), fresh_none _⟩
  · rw [found] at got
    obtain ⟨good, buffer', value⟩ := got
    have fewer : ts.length < bs.length := by
      obtain rfl := CompactSize.decode_canonical _ _ _ found
      have some : 0 < (CompactSize.encode x).length := by
        unfold CompactSize.encode
        split_ifs <;> simp
      rw [List.length_append]
      omega
    rw [readBytes_small found (by omega)]
    have wide : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    have number : x.toBitVec = BitVec.ofNat 64 x.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide]
      rfl
    rw [number] at value
    generalize x.toNat = k at value wide ⊢
    clear number found x
    go_run
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide]
    by_cases little : k ≤ 4000000
    · rw [ite_eq_left little, ite_eq_left little]
      refine rest ⟨?_, ?_, ?_, arena.same ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ spill self little ?_
        (by omega) ?_ ?_ ?_
      · unfold scriptRanges Arena.free
        go_state
      any_goals exact buffer'.same (by region)
      all_goals rv_fact
    · rw [ite_eq_right little, ite_eq_right little]
      refine (large _ _ ⟨?_, ?_, ?_, arena.same ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).mono fun _ h =>
        h.imp fun _ _ ⟨bad, step⟩ => ⟨bad, s, 0#64, 0, step, fresh_none _⟩
      · unfold scriptRanges Arena.free
        go_state
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
