import BtcLean.Impl.ISA.RV64.Parse.HeadTime

/-!
  # The compact target of a header in Core's block reader on RV64

  Checked claims:
  * `headBits`: the function stores the time in the block and copies the compact
    target from the stream to the block, or it throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word}

/-- The compact target is in the block, and the position of the stream is in a
register. -/
def BitsTaken (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (bs : List UInt8) (t : State) : Prop :=
  (HeadMid p lib H cell kind v r m a b size bs 76 t.mem ∧
    t.pc = coreRV64ReadBlockBase + 456#64 ∧ HeadRegs r cell a t.regs ∧
    t.regs 14 = 18446744073709551611#64 ∧ t.regs 15 = readLE t.mem (a + 24#64) 8) ∨
  (bs.length < 80 ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The store of the time and the read of the compact target. -/
theorem headBits (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m)
    (left : Room H m (failRoom + 1))
    (s : HeadMid p lib H cell kind v r m a b size bs 68 heap) (t : State)
    (w : WordTaken p lib H cell kind v r a b size bs 68 (r 2 - 128#64) 428#64 heap t) :
    Leads p lib t (BitsTaken p lib H cell kind v r m a b size bs) := by
  rcases w with ⟨long, at_, regs, env, step, feed, text⟩ | wrong
  swap
  · exact .done (.inr wrong)
  obtain ⟨pc, u, m1⟩ := t
  dsimp only at at_ regs env step feed text
  subst at_
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨u2, u8, u9, u18, u19, kept⟩ := regs
  have low := step.owned (s.since.owned owns.stack)
  have object1 := step.owned (s.since.owned owns.object)
  have code' := code .readBlock
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadBlockBase + 448#64 ∧
    w 10 = a ∧ w 11 = r 2 - 132#64 ∧ w 12 = 4#64 ∧ HeadRegs r cell a w) ∧
    Changes [(r 11 + 68#64, 4), (r 2 - 104#64, 16)] m1 out ∧
    readLE out (r 11 + 68#64) 4 = readLE m1 (r 2 - 128#64) 4 ∧ ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩, by region, by rv_fact; exact half_back, env⟩
    fun w m2 ⟨⟨w1, w10, w11, w12, regs⟩, stores, arrived, env⟩ => ?_
  have ⟨w2, w8, w9, w18, w19, kept⟩ := regs
  have step1 := Since.changes (H := H) stores
    (by simpa using ⟨taken_part object1 (by region), taken_part low (by region)⟩)
  have all : Since H [] [(a, 32), (r 11 + BitVec.ofNat 64 68, 4), (r 2 - 5264#64, 5144),
      (r 2 - 104#64, 48)] (0 + 0) heap m2 :=
    (step.parts (by simpa using ⟨.inl .refl, .inr (.inr (.inl (by region)))⟩)).inside step1 (by
      simpa [Covered] using ⟨.inr (.inl .refl), .inr (.inr (.inr (by region)))⟩)
  have feed2 := feed.since step1 (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  have mid : HeadMid p lib H cell kind v r m a b size bs 72 m2 := s.next site owns (n := 4)
    (by decide) long env all feed2 (text.moved (n := 4) (copy_field (by decide) arrived) (by simp))
  have low2 := step1.owned low
  have left2 := left.still mid.since
  have spare : w 2 - 4176#64 = r 2 - 4320#64 := by rw [w2]; bv_omega
  rv_read (leads_streamRead (n := 4) (d := r 2 - 132#64) (host := env.host) (fail := env.fail)
      (code := env.code) (feed := mid.feed) (stackTaken := by
        rw [spare]
        exact taken_part low2 (by region)) (dstTaken := taken_part low2 (by region))
      (room := left2))
    or (fun none _ thrown => .inr ⟨by
      have := takeBytes_none none
      rw [List.length_drop] at this
      omega, thrown⟩)
    with xs rest q m3 found less same step2 feed3 text3
  obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
  rw [List.length_drop] at enough
  rw [spare] at step2
  have low3 := step2.owned low2
  have object3 := step2.owned (step1.owned object1)
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨⟨streamOwned, _, _, _⟩, _, _, _⟩ := feed3
  have code' := code .readBlock
  rv_run code' 456
  refine leads_held (known := fun w out => (HeadRegs r cell a w ∧
    w 14 = 18446744073709551611#64 ∧ w 15 = readLE m3 (a + 24#64) 8) ∧
    Changes [(r 11 + 72#64, 4)] m3 out ∧
    readLE out (r 11 + 72#64) 4 = readLE m3 (r 2 - 132#64) 4 ∧ ParseHost p lib H cell kind v out)
    ⟨⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by rv_fact,
      by rv_fact⟩, by region, by rv_fact; exact half_back, env⟩
    fun w m4 ⟨⟨regs, w14, w15⟩, stores4, arrived4, env⟩ => ?_
  have step3 := Since.changes (H := H) stores4 (by simpa using taken_part object3 (by region))
  have rest : Since H [] [(a, 32), (r 11 + BitVec.ofNat 64 72, 4), (r 2 - 5264#64, 5144),
      (r 2 - 104#64, 48)] (0 + 0) m2 m4 :=
    (step2.free.parts (by simpa using ⟨.inl .refl, .inr (.inr (.inl (by region))),
      .inr (.inr (.inl (by region)))⟩)).inside step3 (by simp [Covered, Part.refl])
  refine .done (.inl ⟨mid.next site owns (n := 4) (by decide) (by omega) env rest
    (feed3.since step3 (by simpa using by region) (by simpa using by region))
    (text3.moved (n := 4) (copy_field (by decide) arrived4) (by simp)), rfl, regs, w14, ?_⟩)
  dsimp only
  rw [w15]
  have same := step3.copy (feed3.objectTaken) (by simpa using by region)
  rv_fact

end BtcLean.Impl.ISA.RV64.Parse
