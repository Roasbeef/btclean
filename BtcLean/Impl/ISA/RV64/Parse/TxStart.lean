import BtcLean.Impl.ISA.RV64.Parse.TxMid
import BtcLean.Impl.ISA.RV64.Parse.TxPlan
import BtcLean.Impl.ISA.RV64.Parse.WitnessAllowed

/-!
  # The start of Core's transaction reader on RV64

  Checked claims:
  * `txStart`: the function allocates the object and reads the version.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- Continue with some facts about the registers and the memory only. -/
theorem leads_held {p : Permissions} {lib : Library} {pc : Word} {r : Nat → Word} {m : Memory}
    {post : State → Prop} {known : (Nat → Word) → Memory → Prop} (h : known r m)
    (k : ∀ w heap, known w heap → Leads p lib ⟨pc, w, heap⟩ post) :
    Leads p lib ⟨pc, r, m⟩ post := k r m h

/-- The function has read the version, and the two vectors on its stack are
empty. -/
structure TxOpen (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (c : Nat)
    (rest : List UInt8) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state between two calls. -/
  mid : TxMid p lib H cell kind v r m a b size o ver c rest heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The argument. -/
  u22 : u 22 = r 10
  /-- The parameter for witnesses. -/
  u8 : u 8 = 1#64
  /-- The other registers. -/
  kept : Keeps [3, 4] u r
  /-- The empty vector of inputs. -/
  ins : readLE heap (r 2 - 176#64) 8 = 0#64 ∧ readLE heap (r 2 - 168#64) 8 = 0#64 ∧
    readLE heap (r 2 - 160#64) 8 = 0#64
  /-- The empty vector of outputs. -/
  outs : readLE heap (r 2 - 152#64) 8 = 0#64 ∧ readLE heap (r 2 - 144#64) 8 = 0#64 ∧
    readLE heap (r 2 - 136#64) 8 = 0#64

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b o : Word}
  {size c n : Nat} {ver : UInt32} {bs rest rest' : List UInt8} {m heap out : Memory}
  {r u : Nat → Word}

/-- The four lower bytes of a sign-extended number. -/
theorem signed_word (x : BitVec 32) : ((BitVec.signExtend 64 x >>> 0).setWidth 32).setWidth 64 =
    x.setWidth 64 := by
  bv_decide

set_option maxRecDepth 65536 in
/-- The code in front of the first allocation. -/
theorem txStart (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (env : ParseHost p lib H cell kind v m) (feed : StreamAt p H a b size bs m)
    (pair : PairAt p H (r 10) a m) (allow : WitnessAllowed p (r 10) m)
    (room : Room H m (3 * bs.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadTxBase, r, m⟩ fun t =>
      (∃ o ver rest, Codec.decode bs = some (ver, rest) ∧ rest.length + 4 = bs.length ∧
        t.pc = coreRV64ReadTxBase + 298#64 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 2 - 176#64 ∧
        TxOpen p lib H cell kind v r m a b size o ver 1 rest t.regs t.mem) ∨
      (Codec.decode (α := UInt32) bs = none ∧ Thrown t) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, result, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨_, value⟩ := known
  obtain ⟨f, ptr, given, one'⟩ := allow.flag
  have ⟨flagShown, flagFixed⟩ := given
  have code' := code .readTx
  rv_run code'
  refine leads_pause (known := fun heap => ReaderFrame r v heap ∧
    Changes [(r 2 - 368#64, 368)] m heap ∧ readLE heap (r 2 - 320#64) 8 = r 11 ∧
    readLE heap f 1 = 1#64 ∧ ParseHost p lib H cell kind v heap)
    ⟨by constructor <;> rv_fact, by region, by rv_fact, by rv_fact, env⟩
    fun m1 ⟨frame, changes, there, yes, env⟩ => ?_
  have now := Since.changes (H := H) changes
    (by simpa using taken_part owns.stack (b := r 2 - 368#64) (k := 368) (by region))
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have code' := code .readTx
  have low := now.owned owns.stack
  have left : Room H m1 (units 184 + (3 * bs.length + 98 + scriptRoom)) :=
    (room.still now).less (by unfold units; omega)
  rv_heap (leads_new (n := 184) heaps (room := left.less (Nat.le_add_right _ _))) with q m2 same keeps
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have grant : H.Grant [(r 2 - 4992#64, 4624)] m1 m2 184 (q 10) :=
    grant_parts ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ (by simpa using by region)
  clear g1 g2 g3 g4 g5 g6 g7 g8 g9
  obtain ⟨o, q10⟩ : ∃ o, q 10 = o := ⟨_, rfl⟩
  rw [q10] at grant
  have now : Since H [] [(r 2 - 4992#64, 4992)] 0 m m1 :=
    now.parts (by simpa using by region)
  have object := RowBlock.granted env.low now grant (by decide)
  have step := Since.grant grant
  have both : Since H [] [(r 2 - 4992#64, 4992)] 1 m m2 :=
    (now.after step (by simpa [Covered] using by region)).less (by decide)
  have flag := both.copy owns.pair (by simpa using four)
  have saved := step.copy (taken_part low (b := r 2 - 368#64) (k := 368) (by region))
    (by simpa using by region)
  have there : readLE m2 (r 2 - 320#64) 8 = r 11 := by rv_fact
  have ptr' : readLE m2 (r 10) 8 = f := by rv_fact
  have yes' : readLE m2 f 1 = 1#64 := (given.first same 1 (by decide)).trans yes
  have ⟨objectOwned, objectTaken, _, _, _⟩ := object
  have offStack := object.apart owns.stack
  have offPair := object.apart owns.pair
  have offStream := object.apart owns.stream
  have offBytes := object.apart owns.bytes
  have code' := env.code .readTx
  rv_run code'
  refine leads_held (known := fun w heap => (w 1 = coreRV64ReadTxBase + 148#64 ∧
    w 2 = r 2 - 368#64 ∧ w 8 = 1#64 ∧ w 10 = a ∧ w 11 = r 2 - 280#64 ∧ w 12 = 4#64 ∧
    w 22 = r 10 ∧ Keeps [3, 4] w r) ∧ Changes [(r 2 - 368#64, 248), (o, 184)] m2 heap ∧
    readLE heap (r 2 - 328#64) 8 = o ∧ readLE heap (r 2 - 320#64) 8 = r 11 ∧
    ParseHost p lib H cell kind v heap ∧
    (readLE heap (r 2 - 176#64) 8 = 0#64 ∧ readLE heap (r 2 - 168#64) 8 = 0#64 ∧
      readLE heap (r 2 - 160#64) 8 = 0#64) ∧ readLE heap (r 2 - 152#64) 8 = 0#64 ∧
      readLE heap (r 2 - 144#64) 8 = 0#64 ∧ readLE heap (r 2 - 136#64) 8 = 0#64)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩, by region, by rv_fact, by rv_fact, env,
      ⟨by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact⟩
    fun w m3 ⟨⟨w1, w2, w8, w10, w11, w12, w22, kept⟩, stores, here, there, env, ⟨i1, i2, i3⟩, o1, o2, o3⟩ => ?_
  have low2 := both.owned owns.stack
  have local' : H.Owned m2 (r 2 - 368#64) 248 := taken_part low2 (by region)
  have step2 := Since.changes (H := H) stores (by simpa using ⟨local', objectTaken⟩)
  have low3 := step2.owned low2
  have feed3 := (feed.since both (by simpa using one) (by simpa using two)).since step2
    (by simpa using ⟨by region, offStream⟩) (by simpa using ⟨by region, offBytes⟩)
  have left3 : Room H m3 (3 * bs.length + 98 + scriptRoom) :=
    (left.after step (Nat.le_refl _)).still step2
  rv_read (leads_streamRead (n := 4) (d := r 2 - 280#64) (host := env.host) (fail := env.fail)
      (code := env.code) (feed := feed3) (stackTaken := taken_part low3 (by rv_side))
      (dstTaken := taken_part low3 (by region)) (room := left3.less (by unfold scriptRoom; omega)))
    or (fun none _ thrown => .inr ⟨word32_none (takeBytes_none none), thrown⟩)
    with x rest q2 m4 found less same2 step3 feed4 text
  obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
  obtain ⟨ver, decoded, value'⟩ := word32_some enough
  have version := value' _ _ text
  rw [w2] at step3
  have locals := step3.copy (taken_part low3 (b := r 2 - 232#64) (k := 232) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have words := step3.copy (taken_part low3 (b := r 2 - 328#64) (k := 16) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have code' := env.code .readTx
  rv_run code'
  rv_run code' 298
  rv_run code' 298
  refine leads_held (known := fun u out => (u 2 = r 2 - 368#64 ∧ u 8 = 1#64 ∧ u 22 = r 10 ∧
    u 10 = r 10 ∧ u 11 = r 2 - 176#64 ∧ Keeps [3, 4] u r) ∧
    Changes [(r 2 - 344#64, 16), (r 2 - 128#64, 4)] m4 out ∧
    readLE out (r 2 - 128#64) 4 = ver.toBitVec.setWidth 64 ∧
    readLE out (r 2 - 336#64) 8 = r 2 - 176#64 ∧ ParseHost p lib H cell kind v out)
    ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by region,
      by rv_fact; exact signed_word _, by rv_fact, env⟩
    fun u m5 ⟨⟨u2, u8, u22, u10, u11, kept⟩, stores, version, arg, env⟩ => ?_
  have low4 := step3.owned low3
  have step4 := Since.changes (H := H) stores
    (by simpa using ⟨taken_part low4 (by region), taken_part low4 (by region)⟩)
  have wide : Since H [] [(a, 32), (r 2 - 4992#64, 4992)] 1 m m2 :=
    both.parts (by simp [Part.refl])
  have next : Since H [] [(a, 32), (r 2 - 4992#64, 4992)] (1 + 0) m m3 :=
    wide.trans step2 (by simp) (by
      simpa using ⟨.inl (.inr (by region)), .inr object.fresh⟩)
  have more := next.after step3.free
    (by simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩)
  have all := (more.after step4
    (by simpa [Covered] using ⟨.inr (by region), .inr (by region)⟩)).less (d := 1) (by decide)
  have block := ((object.since step2).since step3).since step4
  have feed5 := feed4.since step4 (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  have pair5 := pair.since all (by simpa using ⟨eight, four⟩)
  have top (heap : Memory) (own : H.Owned heap (r 2 - 4992#64) 4992) :
      H.Owned heap (r 2 - 120#64) 120 := taken_part own (by region)
  have frame5 : ReaderFrame r v m5 := (((frame.copied
    (step.copy (top _ low) (by simpa using by region))).copied
    (step2.copy (top _ low2) (by simpa using ⟨by region, by region⟩))).copied
    (step3.copy (top _ low3) (by simpa using ⟨by region, by region, by region⟩))).copied
    (step4.copy (top _ low4) (by simpa using ⟨by region, by region⟩))
  refine .done (.inl ⟨o, ver, _, decoded, by simp; omega, rfl, u10, u11,
    ⟨env, frame5, feed5, pair5, all, block, arg, by rv_fact, by rv_fact, version⟩, u2, u22, u8, kept,
    ⟨by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact⟩)

end BtcLean.Impl.ISA.RV64.Parse
