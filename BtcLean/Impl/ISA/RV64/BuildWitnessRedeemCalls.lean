import BtcLean.Impl.ISA.RV64.BuildWitnessRedeemKept

/-!
# btcd's search in a P2SH input on RV64, call by call

btcd's `buildWitnessProgram` takes the redeem script from a P2SH input: it checks that
the input script has only pushes, and it takes the last push.

Checked claims:

* `At.scan`: `IsPushOnlyScript` accepts an input script with only pushes.
* `At.take`: `finalOpcodeData` returns its last push.

Both calls keep the saved arguments of the function.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (LiveTables word)
open BtcLean.Impl.ISA.FinalToken (last Slice)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory}
  {sp vm data ptr cap ra g bit place : Word} {bytes sig : List UInt8} {s : State}

/-- The state in the function when it starts its next step at `place`. Since the
memory `m`, only the lower part of the stack area has changed. -/
structure At (place : Word) (m : Memory) (sp vm ptr cap ra g bit : Word) (sig : List UInt8)
    (s : State) : Prop where
  /-- The position. -/
  pc : s.pc = place
  /-- The registers. -/
  regs : s.regs 2 = sp ∧ s.regs 27 = g
  /-- The writes. -/
  framed : Framed m s.mem (lowest sp) 416
  /-- The saved words. -/
  kept : Kept s.mem sp vm ptr (word sig.length) cap ra bit

/-- Writes to the lower part of the stack area. -/
theorem low_framed (h : Framed m out (lowest sp) 416) : Framed m out (lowest sp) 505 :=
  framed_part (off := 0) (by rwa [show lowest sp + 0 = lowest sp from BitVec.add_zero _])
    (by decide)

/-- A store at the bottom of the frame of the function. -/
theorem slot_framed {off v : Word} {n : Nat} (fits : off.toNat + n ≤ 64) :
    Framed m (storeLE n m (sp + off) v) (lowest sp) 416 := by
  have := (Framed.write (m := m) (heap := m) (sp := sp) (size := 64) (v := v) fits
    (fun _ _ _ => rfl))
  refine framed_part (off := 352) (k := 64) ?_ (by decide)
  rwa [(lowest_at sp).1]

/-- The part of the area above the calls belongs to the function. -/
theorem RedeemAccess.own {allow : Word → Prop} (h : Span allow (lowest sp) 505) :
    Span allow sp 153 := by
  have := h.field 352 153 (by decide)
  rwa [show lowest sp + BitVec.ofNat 64 352 = sp from (lowest_at sp).1] at this

/-- The frame of the function is aligned. -/
theorem lined (h : (lowest sp).toNat % 8 = 0) : sp.toNat % 8 = 0 := by
  rw [← (lowest_at sp).1, BitVec.toNat_add, show (352 : Word).toNat = 352 from rfl]
  omega

/-- For an input script with only pushes, `IsPushOnlyScript` returns true. -/
theorem At.scan (h : At (btcdRV64BuildWitnessProgramBase + 90) m sp vm ptr cap ra g bit sig s)
    (no : s.regs 10 = 0) (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig)
    (marker : DataAccess p.readable (vm + 82) 1) (marked : readLE s.mem (vm + 82) 1 = 1)
    (some' : sig ≠ []) (pushes : Script.isPushOnly sig = true) :
    CheckedArrives p s (fun t =>
      At (btcdRV64BuildWitnessProgramBase + 204) m sp vm ptr cap ra g bit sig t ∧
      t.regs 10 = 1) := by
  obtain ⟨pc, ⟨top, thread⟩, framed, kept⟩ := h
  obtain ⟨_, r, heap⟩ := s
  dsimp only at pc top thread framed kept no marked
  subst pc
  have full : word sig.length ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    have short := access.short
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact some' (List.length_eq_zero_iff.mp this)
  have now := code.after access.write (low_framed framed)
  obtain ⟨⟨_, rs, mem⟩, one, rfl, link, top', g', a0, a1, a2, same⟩ :=
    callPushOnly now.1.1 now.1.2 (RedeemAccess.own access.read) (lined access.aligned) top no
      kept.2.1 marker marked kept.2.2.1 kept.2.2.2.1 kept.2.2.2.2.1 full
  dsimp only at link top' g' a0 a1 a2 same
  subst mem
  have env := access.after (low_framed framed)
  obtain ⟨_, t, two, _, step, ⟨pc', _, rsp, g₂, yes, _, area, _⟩, incoming⟩ :=
    PushOnly.returns_preserving (r := rs) (bytes := sig) (sp := sp + (-104))
      (by rw [g', thread, a0]; exact env.push) env.scanned env.parsed
      (by rw [top', BitVec.add_assoc]; exact (BitVec.add_zero sp).symm) a1
      (by rw [link]; decide +kernel)
      (by
        rw [g', thread, (lowest_at sp).2.1]
        exact env.deep (by decide)) env.disabled
      (by rw [a0]; exact env.contents) env.live env.short (by rw [a2]; exact env.fits.1)
      (by rw [a2]; exact env.fits.2) (Spend.parses_of_isPushOnly pushes)
  rw [(lowest_at sp).2.2] at area
  have after := framed_part (n := 416) area (by decide)
  rw [top'] at incoming
  exact ⟨t, one.trans (two.tail step), ⟨pc'.trans link,
    ⟨rsp.trans top', g₂.trans (g'.trans thread)⟩,
    fun a n away => (after a n away).trans (framed a n away), kept.after after incoming⟩,
    yes.trans (by rw [pushes]; rfl)⟩

/-- Then `finalOpcodeData` returns the last push of the input script. -/
theorem At.take (h : At (btcdRV64BuildWitnessProgramBase + 204) m sp vm ptr cap ra g bit sig s)
    (yes : s.regs 10 = 1) (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig)
    (some' : sig ≠ []) (pushes : Script.isPushOnly sig = true) :
    CheckedArrives p s (fun t =>
      At (btcdRV64BuildWitnessProgramBase + 244) m sp vm ptr cap ra g bit sig t ∧
      Slice ptr sig (last sig) (t.regs 10) (t.regs 11) (t.regs 12)) := by
  obtain ⟨pc, ⟨top, thread⟩, framed, kept⟩ := h
  obtain ⟨_, r, heap⟩ := s
  dsimp only at pc top thread framed kept yes
  subst pc
  have now := code.after access.write (low_framed framed)
  obtain ⟨⟨_, rs, mem⟩, one, rfl, link, top', g', a0, a1, a2, a3, same⟩ :=
    callFinal now.1.1 now.1.2 (RedeemAccess.own access.read) (lined access.aligned) top yes
      kept.2.2.1 kept.2.2.2.1 kept.2.2.2.2.1
  dsimp only at link top' g' a0 a1 a2 a3 same
  subst mem
  have env := access.after (low_framed framed)
  obtain ⟨t, two, pc', rsp, g₂, slice, area, incoming⟩ :=
    FinalData.returns (r := rs) (b := lowest sp) (bytes := sig)
      (by rw [g', thread, a1]; exact env.final) env.taken env.parsed
      (top'.trans (lowest_at sp).1.symm) a0 a2 some'
      (by rw [g', thread]; exact env.deep (by decide))
      env.disabled (by rw [a1]; exact env.contents) env.live env.short
      (by rw [a3]; exact env.fits.1) (by rw [a3]; exact env.fits.2)
      (Spend.parses_of_isPushOnly pushes)
  rw [link] at pc'
  rw [a1] at slice
  rw [(lowest_at sp).1] at rsp incoming
  have after := framed_part (off := 0) (n := 416)
    (by rwa [show lowest sp + 0 = lowest sp from BitVec.add_zero _]) (by decide)
  exact ⟨t, one.trans two, ⟨pc'.trans (by decide +kernel), ⟨rsp, g₂.trans (g'.trans thread)⟩,
    fun a n away => (after a n away).trans (framed a n away), kept.after after incoming⟩, slice⟩

end BtcLean.Impl.ISA.RV64.BuildWitness
