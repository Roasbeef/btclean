import RattleCycle
import RattleMemoryRun
import RattleObservations

/-!
  # One instruction cycle with concrete physical replies

  A fetch may request earlier bytes of the same aligned block again.
  The physical responder reads those bytes from the same contents as
  the newly requested byte. After decoding, data reads and writes use
  the same mapping and every choice of unspecified flags must succeed.

  Checked claims:
  * Fetching the bytes at the current PC works against the physical array.
  * A checked dispatch implies a complete cycle for this responder.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open _root_.X86.Decode (Dialect)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {α : Type} {bias : Nat} {ram : Contents} {post : Contents → α → Prop}
  {tree next : Prog α} {pc : Word} {held : Bytes} {m : Memory} {n : Nat}
  {permit : Word → Prop}

private theorem parcels_succ (m : Memory) (pc : Word) (n : Nat) :
    parcels m pc (n + 1) = m pc :: parcels m (pc + 1) n := by
  unfold parcels
  rw [List.ofFn_succ]
  congr 1
  · simp
  · apply congrArg List.ofFn
    funext i
    simp [BitVec.add_assoc, BitVec.ofNat_add]
    rw [BitVec.add_comm 1#64]

private theorem fetch_run (h : Fetches tree pc held (parcels m pc n) next)
    (span : UserSpan permit pc n) (mem : Backs bias ram m)
    (cached : held.loc.map ram.get = held.map Prod.snd)
    (tail : RamRun bias post ram next) : RamRun bias post ram tree := by
  induction n generalizing tree pc held with
  | zero =>
    have eq : tree = next := by simpa [Fetches, parcels] using h
    exact eq.symm ▸ tail
  | succ n ih =>
    rw [parcels_succ, Fetches] at h
    obtain ⟨k, rfl, hk⟩ := h
    have user : pc.toNat < 2 ^ 47 := by simpa using (span.2 0 (Nat.zero_lt_succ _)).1
    refine .translate user ?_
    let pa := bias + pc.toNat
    obtain ⟨f, load, rest⟩ := hk pa
    rw [load]
    apply RamRun.fetch
    have stable : (retained pa held).loc.map ram.get = (retained pa held).map Prod.snd := by
      unfold retained
      split
      · rfl
      exact cached
    have value : ram.get pa = m pc := mem _ user
    rw [List.map_cons, value, stable]
    refine ih rest (span.field 1 n (by omega)) ?_
    simp only [Bytes.loc, List.map_cons, value]
    exact congrArg (m pc :: ·) stable

/-- The concrete responder produces the expected byte sequence, including
all retained instruction bytes, and then runs the supplied continuation. -/
theorem Fetches.realize (h : Fetches tree pc [] (parcels m pc n) next)
    (span : UserSpan permit pc n) (mem : Backs bias ram m)
    (tail : RamRun bias post ram next) : RamRun bias post ram tree :=
  fetch_run h span mem rfl tail

variable {p : RV64.Permissions} {r : Regs} {last : Memory} {d : Dialect}
  {body : Prog (Unit × Regs)} {goal : Regs → Prop}

/-- A successful fetch followed by permitted dispatch effects for all
local choices runs the cycle to the specified registers and memory. -/
theorem cycle_realize
    (fetch : Fetches (instructionCycle ⟨d.cpu, r⟩ r) r.rip [] (parcels m r.rip n) body)
    (effects : Resolves (fun t => ∃ q, Effects p m t last q ∧ goal q) body)
    (span : UserSpan permit r.rip n) (page : bias % pageBytes = 0) (mem : Backs bias ram m) :
    RamRun bias (fun out q => Backs bias out last ∧ goal q) ram
      (instructionCycle.run d.cpu r) := by
  have run : RamRun bias (fun out x => Backs bias out last ∧ goal x.2) ram
      (instructionCycle ⟨d.cpu, r⟩ r) := by
    refine fetch.realize span mem (effects.realize ?_)
    rintro t ⟨q, eff, done⟩
    exact eff.realize page mem fun _ agree => ⟨agree, done⟩
  exact run.bind (fun x => .ret x.2) fun _ _ done => .ret done

/-- A dispatch covering the decoded instruction suffices for a physical
execution of the entire Rattle cycle with matching registers and memory.
This holds for every resolution of the local processor choices. -/
theorem cycle_ram {s t : State} {i : Instr} (quiet : Ordinary r) (dial : d = intel ∨ d = amd)
    (span : UserSpan p.executable r.rip n)
    (decoded : decodeBytes d (parcels s.mem r.rip n) = some i)
    (eff : Handles p s t r d.cpu i n) (page : bias % pageBytes = 0)
    (mem : Backs bias ram s.mem) :
    RamRun bias (fun out q => Backs bias out t.mem ∧ Controls r q ∧
      q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags) ram
      (instructionCycle.run d.cpu r) := by
  have len : (parcels s.mem r.rip n).length = n := by simp [parcels]
  obtain ⟨body, fetch, events⟩ := cycle_resolves (p := p) (m := s.mem) (last := t.mem)
    (post := fun q => q.rip = t.pc ∧ SameGprs t q ∧ Flat q ∧ SameFlags t.flags q.flags)
    (permit := p.executable) quiet dial (by rwa [len]) decoded (by rw [len]; exact eff)
  exact cycle_realize fetch events span page mem

#assert_axioms Fetches.realize
#assert_axioms cycle_realize
#assert_axioms cycle_ram

end BtcLean.Impl.ISA.X86.Rattle
