import BtcLean.Impl.ISA.RV64.Parse.TxLegacy

/-!
  # The flags of a transaction in Core's transaction reader on RV64

  Checked claims:
  * `txFlag`: if the first vector is empty, the function reads one more byte.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- The function has read the flags `f`, which are not zero. The two vectors on
its stack are still empty. -/
structure TxFlagged (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (c : Nat)
    (f : UInt8) (rest : List UInt8) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state between two calls. -/
  mid : TxMid p lib H cell kind v r m a b size o ver c rest heap
  /-- The flags. -/
  flag : readLE heap (r 2 - 296#64) 8 = f.toBitVec.setWidth 64
  /-- The empty vector of inputs. -/
  ins : readLE heap (r 2 - 176#64) 8 = 0#64 ∧ readLE heap (r 2 - 168#64) 8 = 0#64 ∧
    readLE heap (r 2 - 160#64) 8 = 0#64
  /-- The empty vector of outputs. -/
  outs : readLE heap (r 2 - 152#64) 8 = 0#64 ∧ readLE heap (r 2 - 144#64) 8 = 0#64 ∧
    readLE heap (r 2 - 136#64) 8 = 0#64
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The argument. -/
  u22 : u 22 = r 10
  /-- The parameter for witnesses. -/
  u8 : u 8 = 1#64
  /-- The other registers. -/
  kept : Keeps [3, 4] u r

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d o : Word}
  {size c n most all : Nat} {ver : UInt32} {tail rest : List UInt8} {ins : CountedList TxIn}
  {m heap out : Memory} {r u : Nat → Word}

/-- The transaction without inputs and outputs. -/
theorem rest_empty : decodeRest ver (0x00 :: 0x00 :: rest) =
    (Codec.decode (α := UInt32) rest).map fun z => (.empty ver z.1, z.2) := by
  change decodeEmpty ver rest = _
  rw [decodeEmpty, Option.bind_eq_bind]
  cases Codec.decode (α := UInt32) rest <;> rfl

set_option maxRecDepth 65536 in
/-- The flags. -/
theorem txFlag (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (paid : c + 3 * rest.length ≤ most) (found : tail = 0x00 :: rest)
    (i1 : readLE heap (r 2 - 176#64) 8 = 0#64) (i2 : readLE heap (r 2 - 168#64) 8 = 0#64)
    (i3 : readLE heap (r 2 - 160#64) 8 = 0#64)
    (z1 : readLE heap (r 2 - 152#64) 8 = 0#64) (z2 : readLE heap (r 2 - 144#64) 8 = 0#64)
    (z3 : readLE heap (r 2 - 136#64) 8 = 0#64) (u2 : u 2 = r 2 - 368#64) (u8 : u 8 = 1#64)
    (u22 : u 22 = r 10) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 302#64, u, heap⟩ fun t =>
      TxDrafted p lib H cell kind v r m a b size o ver most tail t ∨
      ∃ f rest' , rest = f :: rest' ∧ f ≠ 0 ∧ t.pc = coreRV64ReadTxBase + 690#64 ∧
        TxFlagged p lib H cell kind v r m a b size o ver c f rest' t.regs t.mem := by
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨pairShown, pairTaken, target⟩ := s.pair
  have code' := code .readTx
  rv_run code'
  rv_run code'
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadTxBase + 680#64 ∧
    w 2 = r 2 - 368#64 ∧ w 8 = 1#64 ∧ w 10 = a ∧ w 11 = r 2 - 281#64 ∧ w 12 = 1#64 ∧
    w 22 = r 10 ∧ Keeps [3, 4] w r) ∧
    Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] heap out ∧
    ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩,
      by region, env⟩
    fun w m1 ⟨⟨w1, w2, w8, w10, w11, w12, w22, kept⟩, stores, env⟩ => ?_
  have ⟨s, _⟩ := s.local site owns stores env
  have low := s.since.owned owns.stack
  have feed := s.feed
  have left : Room H m1 (100 + scriptRoom) := whole.after s.since (by omega)
  have ⟨host, _, _, _, _, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  rv_read (leads_streamRead (n := 1) (d := r 2 - 281#64) (host := env.host) (fail := env.fail)
      (code := env.code) (feed := feed) (stackTaken := taken_part low (by rv_side))
      (dstTaken := taken_part low (by region)) (room := left.less (by unfold scriptRoom; omega)))
    or (fun none _ thrown => .inl (.inr ⟨by
      rw [found, List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp (takeBytes_none none))]
      rfl, thrown⟩))
    with x rest1 q m2 taken less same step feed2 text
  obtain ⟨some, rfl, rfl⟩ := takeBytes_some taken
  obtain - | ⟨f, rest'⟩ := rest
  · simp at some
  have byte : readLE m2 (r 2 - 281#64) 1 = f.toBitVec.setWidth 64 := by
    have := text 0 (by simp)
    simp only [Tokenizer.word, BitVec.add_zero] at this
    simp [readLE, this]
  rw [w2] at step
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have s := s.next site owns step env feed2
    (by simpa [Covered] using ⟨.inl .refl, .inr (by region), .inr (by region)⟩)
    (by simpa using ⟨by region, by region, by region⟩)
    (by simpa using ⟨by region, by region, by region⟩)
  have headers := step.copy (taken_part low (b := r 2 - 176#64) (k := 48) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have code' := env.code .readTx
  rv_run code'
  refine leads_held (known := fun u out => (u 2 = r 2 - 368#64 ∧ u 8 = 1#64 ∧ u 22 = r 10 ∧
    Keeps [3, 4] u r) ∧ Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] m2 out ∧
    readLE out (r 2 - 296#64) 8 = f.toBitVec.setWidth 64 ∧ ParseHost p lib H cell kind v out)
    ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by region, by rv_fact, env⟩
    fun u m3 ⟨⟨u2, u8, u22, kept⟩, stores', flag, env⟩ => ?_
  have ⟨s, _⟩ := s.local site owns stores' env
  have headers' := changes_copy (a := r 2 - 176#64) (n := 48) stores'
    (by simpa using ⟨by region, by region⟩)
  have i1' : readLE m3 (r 2 - 176#64) 8 = 0#64 := by rv_fact
  have i2' : readLE m3 (r 2 - 168#64) 8 = 0#64 := by rv_fact
  have i3' : readLE m3 (r 2 - 160#64) 8 = 0#64 := by rv_fact
  have z1' : readLE m3 (r 2 - 152#64) 8 = 0#64 := by rv_fact
  have z2' : readLE m3 (r 2 - 144#64) 8 = 0#64 := by rv_fact
  have z3' : readLE m3 (r 2 - 136#64) 8 = 0#64 := by rv_fact
  refine leads_branch (fun zero => .done (.inl (.inl ?_))) fun other => .done (.inr ?_)
  · obtain rfl : f = 0 := by
      apply UInt8.toBitVec_inj.mp
      exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat zero)
    refine ⟨_, rest', [], [], fun time => .empty ver time, rfl, s, made_empty (by decide) i1'
      (by rv_fact), made_empty (by decide) z1' (by rv_fact), ?_, fun time => fits_empty, ?_, ?_,
      u2, u22, kept⟩
    · rw [found]
      exact rest_empty
    · simp [cost] at paid ⊢
      omega
    · simp [found]
      omega
  · refine ⟨f, rest', rfl, ?_, rfl, ?_⟩
    · rintro rfl
      exact other rfl
    · exact ⟨by simpa [cost] using s, flag, ⟨i1', i2', i3'⟩, ⟨z1', z2', z3'⟩, u2, u22, u8, kept⟩

end BtcLean.Impl.ISA.RV64.Parse
