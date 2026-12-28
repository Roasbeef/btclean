import BtcLean.Impl.ISA.RV64.Decode.Aside
import BtcLean.Impl.ISA.RV64.Decode.NewChunk
import BtcLean.Impl.ISA.RV64.Parse.ReadBytes
import BtcLean.Impl.ISA.X86.BtcdDecode.ArenaAlloc
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadVarInt
import BtcLean.Impl.ISA.X86.BtcdDecode.ScriptRead
import BtcLean.Impl.ISA.X86.Chain.Go.Weaken

/-!
  # The function readScriptBuf in btcd on x86-64

  The function reads the length of a script, takes room for it in the script
  buffer and reads its bytes.

  Checked claims:

  * `leads_readScript`: the function returns the script that the decoder of the
    specification gives. It returns an error exactly if the decoder refuses.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now Pool Fresh Unseen count_le)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ArenaStep BufferAt climb arenaLimit fresh_none
  fresh_across split_apart)
open BtcLean.Impl.ISA.RV64 (Parse.readBytes Parse.takeBytes Parse.readSize)
open BtcLean.Impl.ISA.X86.Go Wide
open BtcLean.Serialize

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {pool : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function has decoded the length `n` and asks the script buffer for room. -/
private theorem leads_scriptAlloc (rt : Runtime G) (msg : MessageLibrary G)
    (gl : ReadGlobals G S) (tables : DecodeTables G S) (pools : ScriptPools G pool)
    (pg : PoolGlobals G S pool) {s : Arena} {n : Nat} {ts : List UInt8}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 56 + 72 + 160 + 184) (scriptCost G s))
    {u : Nat → Word} {g : Flags} {heap : Memory}
    (full : ScriptError G S r m f fs s n (btcdAMD64ReadScriptBase + 398#64))
    (state : ScriptState G S r m s n u heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 72))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40)) (few : n ≤ 4000000)
    (buffer : BufferAt G.base S heap (r 3) ts) (most : s.used + ts.length ≤ arenaLimit)
    (u0 : u 0 = BitVec.ofNat 64 n)
    (table : readLE heap (r 4 + 8#64) 8 = bufferReaderTable)
    (slot : readLE heap (r 4 + 16#64) 8 = r 3) :
    Leads G.p G.lib ⟨btcdAMD64ReadScriptBase + 369#64, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadScriptBase, r, f, m, fs⟩ (scriptRanges r s) (scriptCost G s)
        (ScriptOut G.base S m (r 3) (r 9) s (RV64.Parse.takeBytes n ts))) := by
  obtain ⟨now, code, mid, arena, slot', name', length', count⟩ := state
  unfold scriptRanges at ready now
  unfold Arena.free at ready now
  simp only [List.cons_append, List.nil_append] at now
  have alloc := @leads_alloc G S
  unfold Arena.free at alloc
  have limit := arena.most
  unfold arenaLimit at most limit
  xgo_resume 176
  xgo_run
  have prior := now
  replace now := prior
  xgo_call alloc rt msg gl tables pools pg (s := s) (n := n) with q heap₁ got
  case arena => exact arena.same (by region) (by region)
  replace prior := prior.stores
    (m' := storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64) (by region)
  have back₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64) (r 4) 8 =
      readLE m (r 4) 8 :=
    (Same.read (r := (r 4, 8)) (by region) Part.refl).trans back
  have saved₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64)
      (r 4 + 18446744073709551608#64) 8 = r 5 :=
    (Same.read (r := (r 4 + 18446744073709551608#64, 8)) (by region) Part.refl).trans saved
  have table₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64)
      (r 4 + 8#64) 8 =
      bufferReaderTable :=
    (Same.read (r := (r 4 + 8#64, 8)) (by region) Part.refl).trans table
  have slot₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64)
      (r 4 + 16#64) 8 =
      r 3 :=
    (Same.read (r := (r 4 + 16#64, 8)) (by region) Part.refl).trans slot
  have buffer₀ : BufferAt G.base S
      (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64) (r 3) ts :=
    buffer.same (by region)
  have arg₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64) (r 4 + 56#64) 8 =
      r 9 :=
    (Same.read (r := (r 4 + 56#64, 8)) (by region) Part.refl).trans slot'
  have name₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64)
      (r 4 + 64#64) 8 =
      r 10 :=
    (Same.read (r := (r 4 + 64#64, 8)) (by region) Part.refl).trans name'
  have length₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64)
      (r 4 + 72#64) 8 =
      r 11 :=
    (Same.read (r := (r 4 + 72#64, 8)) (by region) Part.refl).trans length'
  have count₀ : readLE (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64)
      (r 4 + 18446744073709551528#64) 8 = BitVec.ofNat 64 n :=
    (Same.read (r := (r 4 + 18446744073709551528#64, 8)) (by region) Part.refl).trans count
  generalize (storeLE 8 heap (r 4 + 18446744073709551432#64) 7788421#64) = heap₀ at *
  unfold Allocated at got
  by_cases fits : s.used + n ≤ arenaLimit
  · rw [ite_eq_left fits] at got
    obtain ⟨good, len, cap, t, step, fresh⟩ := got
    unfold Arena.free at fresh
    have paid := step.room
    have before := prior.room
    unfold scriptCost at before
    dsimp only at before
    have step' : ArenaStep G.base m heap₁ (r 9) s t (q 0) n (3 * G.fee) :=
      step.across prior.live (fun _ _ _ _ _ _ => id) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ => rfl) (by
          change G.heap.room m + climb G.base t.size ≤
            G.heap.room heap₁ + climb G.base s.size + 3 * G.fee
          change G.heap.room m + _ ≤ G.heap.room heap₀ + _ at before
          change G.heap.room heap₀ + climb G.base t.size ≤
            G.heap.room heap₁ + climb G.base s.size + 0 at paid
          omega)
    have live := prior.live
    dsimp only at live
    replace now := now.credit (k' := climb G.base t.size + 5 * G.fee) (by
      change G.heap.room m + (climb G.base t.size + 5 * G.fee) ≤
        G.heap.room heap₁ + scriptCost G s
      change G.heap.room m + _ ≤ G.heap.room heap₀ + _ at before
      change G.heap.room heap₀ + climb G.base t.size ≤
        G.heap.room heap₁ + climb G.base s.size + 0 at paid
      unfold scriptCost
      omega)
    xgo_run 689
    rcases step.place with ⟨same, place⟩ |
      ⟨c, i, new, more, start, size, off, at_, array, one, two⟩
    · have chunks : t.chunks = s.chunks := by rw [same]
      have table' : t.array = s.array := by rw [same]
      have room : t.room = s.room := by rw [same]
      have was := prior
      replace now := now
      go_new
      clear prior
      refine leads_scriptRead rt gl tables ?_ ready (k := climb G.base t.size + 5 * G.fee)
        (hs := []) (new := []) ?_ ?_ (by xgo_midway) spill self (by omega) (by omega) step'
        (fun c no => ?_) (fresh_across fresh live fun _ _ => id) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · x_fact
      · unfold readRanges readHeld scriptRanges Arena.free
        rw [table', room]
        exact now.less (by region) (by region) (by region) le_rfl le_rfl
      · exact ⟨nofun, nofun, nofun, nofun⟩
      · rw [chunks] at no
        simpa using congrArg List.length no
      all_goals try rw [table', room]
      · region
      · region
      · exact buffer₀.same (by region)
      all_goals x_fact
    · have low : c.size = t.size := size.symm
      have fill : n ≤ c.size := by
        have := step'.at_.inside
        omega
      have data := new.data
      have box := new.box
      have five := new.apart
      have part₁ : Fresh G.base heap₀ heap₁ [] (c.data, n) := data.part (by region)
      have part₂ : Fresh G.base heap₀ heap₁ [] (c.data + BitVec.ofNat 64 n, c.size - n) :=
        data.part (by region)
      rw [at_] at step'
      have was := prior
      replace now := now
      clear fresh data
      go_new
      clear prior
      refine leads_scriptRead rt gl tables ?_ ready (k := climb G.base t.size + 5 * G.fee)
        (p := c.data) (hs := [(c.box, 24), (c.data + BitVec.ofNat 64 n, c.size - n)])
        (new := []) ?_ ?_ (by xgo_midway) spill self (by omega) (by omega) step' (fun c' no => ?_)
        (fresh_across (part₁.more (List.nil_subset _)) live fun _ _ => id) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · x_fact
      · unfold readRanges readHeld scriptRanges Arena.free
        exact now.less (by region) (by region) (by region) le_rfl le_rfl
      · unfold scriptRanges Arena.free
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
      · exact buffer₀.same (by region)
      all_goals x_fact
  · rw [ite_eq_right fits] at got
    obtain ⟨bad, arena', paid⟩ := got
    xgo_run
    rw [ite_eq_right bad]
    unfold arenaLimit at fits
    have short : ¬n ≤ ts.length := by omega
    rw [RV64.Parse.takeBytes, ite_eq_right short]
    refine (full _ _ _ ⟨?_, ?_, by xgo_midway, arena', ?_, ?_, ?_, ?_⟩).mono fun _ h =>
      h.imp fun _ _ ⟨bad, step⟩ => ⟨bad, s, 0#64, 0, step, fresh_none _⟩
    · have before := prior.room
      unfold scriptRanges Arena.free
      simp only [List.cons_append, List.nil_append]
      refine now.credit ?_
      change G.heap.room m + _ ≤ G.heap.room heap₁ + scriptCost G s
      change G.heap.room m + _ ≤ G.heap.room heap₀ + _ at before
      change G.heap.room heap₀ ≤ G.heap.room heap₁ at paid
      dsimp only at before
      unfold scriptCost at before ⊢
      omega
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- RBX has the reader, R9 has the script buffer, R10 and R11 have the name of the
field for the error message. -/
theorem leads_readScript (rt : Runtime G) (msg : MessageLibrary G) (lib : DecodeLibrary G)
    (gl : ReadGlobals G S) (tables : DecodeTables G S) (pools : ScriptPools G pool)
    (pg : PoolGlobals G S pool) (code : Linked G.p BtcdDecodeAMD64.image m) {s : Arena}
    {bs : List UInt8} {n : Nat}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 56 + 72 + 160 + 184) (scriptCost G s))
    (arena : ArenaAt G.base m (r 9) s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 72))
    (self : Owned (reads G.p) (writes G.p) 8 (r 3, 40))
    (dest : Owned (reads G.p) (writes G.p) 1 (r 7, 8)) (table : r 0 = bufferReaderTable)
    (len : r 6 = 8#64) (space : r 8 = 8#64)
    (name : Within S.I (r 10, n)) (shown : Shown (reads G.p) 1 (r 10, n))
    (length : r 11 = BitVec.ofNat 64 n) (some : 0 < n) (few : n ≤ 4096)
    (buffer : BufferAt G.base S m (r 3) bs) (small : bs.length ≤ 4000000)
    (most : s.used + bs.length ≤ arenaLimit) :
    Leads G.p G.lib ⟨btcdAMD64ReadScriptBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ReadScriptBase, r, f, m, fs⟩ (scriptRanges r s) (scriptCost G s)
        (ScriptOut G.base S m (r 3) (r 9) s (RV64.Parse.readBytes bs))) := by
  have large (k : Nat) := scriptError_large (s := s) (k := k) (f := f) (fs := fs) rt lib tables
    ready spill name shown length some few
  have full (k : Nat) := scriptError_full (s := s) (k := k) (f := f) (fs := fs) rt lib tables
    ready spill name shown length some few
  have rest {n : Nat} {ts : List UInt8} {u : Nat → Word} {g : Flags} {heap : Memory} :=
    leads_scriptAlloc (n := n) (ts := ts) (u := u) (g := g) (heap := heap) rt msg gl tables pools
      pg ready (full n)
  unfold scriptRanges Arena.free at ready
  xgo_start 176
  xgo_run
  xgo_call leads_readVarInt (bs := bs) rt gl tables code with q heap got
  · unfold scriptCost; omega
  · exact buffer.same (by region)
  · unfold scriptCost; omega
  obtain found | ⟨⟨x, ts⟩, found⟩ := Option.eq_none_or_eq_some (CompactSize.decode bs)
  · rw [found] at got
    have none : RV64.Parse.readBytes bs = none := by
      simp [RV64.Parse.readBytes, RV64.Parse.readSize, found]
    rw [none]
    xgo_run
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    have paid := now.room
    dsimp only at paid
    unfold scriptCost at paid
    refine ⟨got, s, 0#64, 0, .none (arena.same (by region) (by region)) ?_, fresh_none _⟩
    change G.heap.room m ≤ G.heap.room heap + 8 * G.fee
    change G.heap.room m + _ ≤ G.heap.room heap + _ at paid
    omega
  · rw [found] at got
    obtain ⟨good, buffer', value⟩ := got
    have fewer : ts.length < bs.length := by
      obtain rfl := CompactSize.decode_canonical _ _ _ found
      have some : 0 < (CompactSize.encode x).length := by
        unfold CompactSize.encode
        split_ifs <;> simp
      rw [List.length_append]
      omega
    rw [RV64.Parse.readBytes_small found (by omega)]
    have wide : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    have number : x.toBitVec = BitVec.ofNat 64 x.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide]
      rfl
    rw [number] at value
    generalize x.toNat = k at value wide ⊢
    clear number found x
    xgo_run
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide]
    by_cases little : k ≤ 4000000
    · rw [ite_eq_left little, ite_eq_left little]
      refine rest ⟨?_, ?_, by xgo_midway, arena.same ?_ ?_, ?_, ?_, ?_, ?_⟩ spill self little ?_
        (by omega) ?_ ?_ ?_
      · have stored := now.stores (m' := storeLE 8 heap (r 4 + 18446744073709551528#64)
          (BitVec.ofNat 64 k)) (by region)
        unfold scriptRanges Arena.free
        simp only [List.cons_append, List.nil_append]
        exact stored.less (by region) (by region) (by region) le_rfl (by unfold scriptCost; omega)
      any_goals exact buffer'.same (by region)
      all_goals x_fact
    · rw [ite_eq_right little, ite_eq_right little]
      refine (large k _ _ _ ⟨?_, ?_, by xgo_midway, arena.same ?_ ?_, ?_, ?_, ?_, ?_⟩).mono
        fun _ h => h.imp fun _ _ ⟨bad, step⟩ => ⟨bad, s, 0#64, 0, step, fresh_none _⟩
      · have stored := now.stores (m' := storeLE 8 heap (r 4 + 18446744073709551528#64)
          (BitVec.ofNat 64 k)) (by region)
        unfold scriptRanges Arena.free
        simp only [List.cons_append, List.nil_append]
        exact stored.less (by region) (by region) (by region) le_rfl (by unfold scriptCost; omega)
      all_goals x_fact

end BtcLean.Impl.ISA.X86.BtcdDecode
