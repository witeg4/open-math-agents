// Independent completion check for three fixed residue masks.
bool directSparse(Bits available, Bits chosen, int requiredCount, int n) {
  if (count(chosen) == requiredCount) {
    for (int step = 1; 4 * step < n; ++step)
      for (int start = 0; start + 4 * step < n; ++start) {
        bool progression = true;
        for (int i = 0; i < 5; ++i)
          progression &= bool(chosen & one(start + step * i));
        if (progression)
          return false;
      }
    return true;
  }
  if (!available || count(available) + count(chosen) < requiredCount)
    return false;
  Bits bit = available & -available;
  return directSparse(available ^ bit, chosen | bit, requiredCount, n) ||
         directSparse(available ^ bit, chosen, requiredCount, n);
}

bool direct(const Solver &solver, const std::array<Bits,3> &triple) {
  std::array<bool, 117> fixed{};
  for (int i = 0; i < 3; ++i) {
    const auto &part = solver.dense[i];
    for (int x = part.residue; x < 117; x += 5)
      fixed[x] = triple[i] & one(x / 5);
  }
  const auto &fourth = solver.dense[3];
  const auto &sparse = solver.sparse;
  // For a surviving crossing progression, record its two as-yet undecided
  // sites.
  std::array<Bits, 24> forbidden{};
  for (int step = 1; 4 * step < 117; ++step) {
    if (step % 5 == 0)
      continue;
    for (int start = 0; start + 4 * step < 117; ++start) {
      bool active = true;
      int freeSite = -1, fourthSite = -1;
      for (int j = 0; j < 5; ++j) {
        int x = start + j * step;
        if (x % 5 == sparse.residue)
          freeSite = x / 5;
        else if (x % 5 == fourth.residue)
          fourthSite = x / 5;
        else
          active &= fixed[x];
      }
      if (active)
        forbidden[fourthSite] |= one(freeSite);
    }
  }
  Bits required = sparse.residue < 2 ? one(0) | one(23) : 0;
  for (Bits mask : fourth.masks) {
    Bits available = one(sparse.length) - 1;
    for (int j = 0; j < fourth.length; ++j)
      if (mask & one(j))
        available &= ~forbidden[j];
    if ((available & required) == required &&
        directSparse(available ^ required, required, sparse.weight,
                     sparse.length))
      return true;
  }
  return false;
}
