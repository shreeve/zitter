"""Independent current, position and trajectory checks for null tracks.

Run python3 -B scripts/check_tracks.py with NumPy. The dipole and number
charge come from integration of the actual four-component current over
space. Units have c = hbar = 1. The magnetic tests vary the prescribed
length, with scale denoting its reciprocal.
"""

import numpy as np

from check_spots import ALPHA, column, speed_deficit_root, velocity


def sphere(position):
    x, y, z = position
    den = 1 + x*x + y*y + z*z
    return np.array([2*(x+1j*y)/den, (2-den+2j*z)/den])


def direction(position):
    x, y, z = position
    return np.array([2*x*z-2*y, 2*y*z+2*x, 1-x*x-y*y+z*z]) / (1+x*x+y*y+z*z)


def bloch(position):
    u, v = sphere(position)
    c = 2*u.conjugate()*v
    return np.array([abs(v)**2-abs(u)**2, c.real, -c.imag])


def mixed_wave(matrix, mass, time, position):
    """Shape (4, number of points), or (4,) for a single position."""
    x, y, z = position
    seed = np.array([1+1j*z, 1j*x-y]) / (np.pi * (1+x*x+y*y+z*z)**1.5)
    u, v = matrix @ sphere(position)
    phase = np.exp(1j*mass*time)
    return np.concatenate([seed*u/phase, seed*v*phase])


def flash(matrix, mass, time, sign, fibre):
    """Inverse stereographic map for both possible null readings."""
    uv = np.exp(1j*fibre)*np.array([1, sign*np.exp(-2j*mass*time)])/np.sqrt(2)
    xi, eta = matrix.conj().T @ uv
    den = 1+eta.real
    if den < 1.e-8:
        raise ValueError("Too close to the omitted pole")
    return np.array([xi.real, xi.imag, eta.imag])/den


def quadrature():
    # r = tan(alpha/2) maps (0,pi) onto all positive radii.
    a, w = np.polynomial.legendre.leggauss(24)
    r = np.tan((1+a)*np.pi/4)
    wr = w*r**2*(1+r**2)*np.pi/4
    mu, wm = np.polynomial.legendre.leggauss(8)
    phi = np.arange(12)*np.pi/6
    weights = np.einsum("i,j,k->ijk", wr, wm, np.ones_like(phi)*np.pi/6)
    r, mu, phi = np.meshgrid(r, mu, phi, indexing="ij")
    rho = r*np.sqrt(1-mu**2)
    points = np.array([rho*np.cos(phi), rho*np.sin(phi), r*mu])
    return points.reshape(3, -1), weights.ravel()


def moments(matrix, m, time, grid):
    xyz, dv = grid
    wave = mixed_wave(matrix, m, time, xyz)
    density = (abs(wave)**2).sum(axis=0)
    currents = np.einsum("ix,kij,jx->kx", wave.conj(), ALPHA, wave).real
    return dv @ density, dv @ (xyz[0]*currents[1]-xyz[1]*currents[0])


def check_location():
    rng = np.random.default_rng(4952)
    grid = quadrature()
    moments_err, motion_err, clock_err = [], [], []
    for _ in range(40):
        matrix, _ = np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))
        m, start = rng.uniform(.1, 3.), rng.normal()
        gap = rng.uniform(.15, np.pi/2)/(2*m)
        x = flash(matrix, m, start, 1, rng.normal())
        wave = mixed_wave(matrix, m, start, x)
        v = velocity(wave)
        s = v @ direction(x)
        b = bloch(x)
        number, dipole = moments(matrix, m, start, grid)
        _, delayed = moments(matrix, m, start+np.pi/(4*m), grid)
        mixing = abs(matrix[0, 1]*matrix[1, 1])
        moments_err.extend([abs(number-1), abs(3*dipole-s*b[0]),
                            abs(9*(dipole**2+delayed**2)-4*mixing**2)])
        for y in rng.normal(size=(4, 3)):
            actual = velocity(mixed_wave(matrix, m, start, y))
            motion_err.append(np.linalg.norm(actual - direction(y)*(s*(b @ bloch(y)))))
        for sign in (1, -1):
            z = flash(matrix, m, start+gap, sign, rng.normal())
            m_est = np.arccos(abs(b @ bloch(z)))/(2*gap)
            clock_err.extend([abs(m_est-m), speed_deficit_root(wave),
                              speed_deficit_root(mixed_wave(matrix, m, start+gap, z))])
    print(f"Quadrature error {max(moments_err):.2e}, velocity {max(motion_err):.2e}, "
          f"two-flash clock {max(clock_err):.2e}")
    if max(moments_err+motion_err+clock_err) > 5e-12:
        raise ArithmeticError("Single-flash map, dipole or absolute correlation failed")

    # A true phase of 3*pi/4 folds onto pi/4. The short-gap assumption matters.
    gap = 3*np.pi/(8*m)
    z = flash(matrix, m, start+gap, -1, .7)
    folded = np.arccos(abs(b @ bloch(z)))/(2*gap)
    print(f"Long-gap control, apparent mass divided by true mass {folded/m:.7f}")
    if abs(folded/m-1/3) > 1e-12:
        raise ArithmeticError("Aliasing control failed")


def swept(omega, t, angle):
    x = (1+np.sqrt(2)*np.cos(angle)+1j*np.sin(angle))*np.exp(1j*omega*t)
    return np.array([x.real, x.imag, -np.sin(angle)])


def check_sliding():
    errors = []
    # Rotation is too slow to reach the requested speed at any fixed level
    # in the first two cases. Integrate the angular equation, then recover
    # the speed from positions by centered fourth-order differences.
    for m, speed in [(.001, 1.), (.09, 1.), ((np.sqrt(2)-1)/2, 1.), (.18, 3.)]:
        def rate(theta):
            w = 2*m*(np.sqrt(2)+np.cos(theta))/speed
            return -speed*(w+np.sqrt(2-w*w))/2

        step = .004/speed
        t, theta = 0., 0.
        path = []
        for _ in range(2501):
            point = swept(2*m, t, theta)
            path.append(point)
            errors.append(speed_deficit_root(column(m, t, point)))
            k1 = rate(theta)
            k2 = rate(theta+step*k1/2)
            k3 = rate(theta+step*k2/2)
            k4 = rate(theta+step*k3)
            theta += step*(k1+2*k2+2*k3+k4)/6
            t += step
        p = np.array(path)
        vel = (p[:-4]-8*p[1:-3]+8*p[3:-1]-p[4:])/(12*step)
        errors.append(np.max(abs(np.linalg.norm(vel, axis=1)-speed)))
    print(f"Sliding tracks, largest residual or speed error {max(errors):.2e}")
    if max(errors) > 2.e-8:
        raise ArithmeticError("Sliding track failed")


def check_tracer():
    errors = []
    for theta in np.linspace(-np.pi, 0., 15):
        m = .5/(np.sqrt(2)+np.cos(theta))

        def trace(t):
            return swept(0., t, theta+np.sin(2*m*t)/(2*m*np.sqrt(2)))

        for t in np.linspace(0, np.pi/m, 41):
            point = trace(t)
            h = 1.e-5
            tracer = (trace(t+h)-trace(t-h))/(2*h)
            moving = swept(2*m, t, theta)
            spot = (swept(2*m, t+h, theta)-swept(2*m, t-h, theta))/(2*h)
            errors.extend([np.linalg.norm(tracer - velocity(column(m, t, point))),
                           abs(np.linalg.norm(spot)-1), speed_deficit_root(column(m, t, moving))])
            if t == 0:
                errors.extend([np.linalg.norm(point-moving), abs(tracer @ spot-1/np.sqrt(2))])
        errors.extend([np.linalg.norm(trace(np.pi/(2*m))-trace(0)),
                       np.linalg.norm(trace(np.pi/m)-swept(2*m, np.pi/m, theta))])
    print(f"Tracer versus moving spot, largest error {max(errors):.2e}")
    if max(errors) > 1.e-8:
        raise ArithmeticError("Simultaneous launch failed")


def magnetic(scale, g, position):
    """q B from complex-step spatial derivatives of q A, without a curl formula."""
    def potential(point):
        local = scale*point
        return g*scale*direction(local)/(1+(local*local).sum(axis=0))

    delta = np.eye(3).reshape((3, 3) + (1,)*(position.ndim-1))
    h = 1.e-20/scale
    dx, dy, dz = [potential(position+1j*h*e).imag/h for e in delta]
    return np.array([dy[2]-dz[1], dz[0]-dx[2], dx[1]-dy[0]])


def derivative(path, time, h):
    return (path(time-2*h)-8*path(time-h)+8*path(time+h)-path(time+2*h))/(12*h)


def check_local_field():
    rng = np.random.default_rng(71531)
    errors = []
    for g in (-5., 5.):
        for _ in range(120):
            matrix, _ = np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))
            mass, scale = np.exp(rng.uniform(-2., 2., 2))
            sign = rng.choice([-1, 1])
            phase, drift, wobble = rng.uniform(-2., 2., 3)

            def path(t):
                angle = phase + drift*mass*t + wobble*np.sin(mass*t)
                return flash(matrix, mass, t, sign, angle)/scale

            t = rng.normal()/mass
            x = path(t)
            tangent = derivative(path, t, 3.e-5/mass)
            wave = scale**1.5*mixed_wave(matrix, mass, t, scale*x)
            if g < 0:
                wave = wave[::-1].conj()*[1, -1, 1, -1]
            current = velocity(wave)
            field = magnetic(scale, g, x)
            mag = np.linalg.norm(field)
            inferred = np.linalg.norm(np.cross(field, tangent))/np.sqrt(5*mag)
            errors.extend([speed_deficit_root(wave), abs(inferred/mass-1),
                           abs(abs(current @ field)/mag-1)])
            # Two different sliding rates through the same event.
            other = derivative(lambda u: flash(matrix, mass, u, sign,
                               phase+drift*mass*t+wobble*np.sin(mass*t))/scale,
                               t, 3.e-5/mass)
            slip = tangent-other
            errors.append(np.linalg.norm(np.cross(field, slip))/(mag*(1+np.linalg.norm(slip))))

    print(f"Local field, mass and sliding direction, largest error {max(errors):.2e}")
    if not np.isfinite(errors).all() or max(errors) > 1.e-8:
        raise ArithmeticError("Local magnetic calibration failed")


def periodic_launch(matrix, mass, scale, start, sign, angle, slide):
    """Realize a chosen signed velocity along the field at one event."""
    point = flash(matrix, mass, start, sign, angle)
    den = 1+point@point
    rate = mass+2*scale*slide/den
    pair = matrix@sphere(point)
    distance = abs(pair+matrix[:, 1])
    # At the omitted point the mixed coordinates equal minus column two.
    # Protect the farther coordinate and determine the other by the phase.
    i = np.argmax(distance)
    rate -= 2*i*mass
    width = min(1., distance[i]/abs(pair[i]))

    def path(t):
        phi = width/2*np.sin(rate/(mass*width)*np.sin(2*mass*(t-start)))
        return flash(matrix, mass, t, sign, angle+phi+2*i*mass*(t-start))/scale

    return path, i


def check_periodic_launch():
    rng = np.random.default_rng(1109)
    errors = []
    branches = set()
    balanced = np.array([[1., 1.], [-1., 1.]])/np.sqrt(2)
    # Include the origin and a case where the first coordinate lands
    # exactly on the first component of the omitted point.
    cases = [(balanced, 2., 1., 0., 1, 0.), (balanced, .9, 1.2, 0., -1, np.pi)]
    for _ in range(48):
        matrix, _ = np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))
        mass, scale = np.exp(rng.uniform(-1., 1., 2))
        cases.append((matrix, mass, scale, rng.normal()/mass, rng.choice([-1, 1]), rng.normal()))
    for matrix, m, scale, start, sign, angle in cases:
        x = flash(matrix, m, start, sign, angle)/scale
        field = magnetic(scale, 5., x)
        minimum = m*np.sqrt(5/np.linalg.norm(field))
        tangents = []
        for slide in (0., -minimum, minimum):
            path, i = periodic_launch(matrix, m, scale, start, sign, angle, slide)
            branches.add(i)
            tangent = derivative(path, start, 2.e-5/m)
            tangents.append(tangent)
            errors.extend([np.linalg.norm(scale*(x-path(start))),
                           abs(np.linalg.norm(tangent)/np.hypot(slide, minimum)-1),
                           abs((direction(scale*x)@tangent-slide)/minimum)])
            for dt in np.linspace(0, np.pi/m, 25):
                t = start+dt
                y = path(t)
                wave = mixed_wave(matrix, m, t, scale*y)
                errors.extend([speed_deficit_root(wave),
                               np.linalg.norm(scale*(path(t+np.pi/m)-y)),
                               abs(np.linalg.norm(bloch(scale*y)-bloch(scale*x)) -
                                   2*abs(np.sin(m*dt)))])
        errors.append(np.linalg.norm(tangents[1]+tangents[2]-2*tangents[0])/minimum)
    endpoint, _ = periodic_launch(*cases[0], 0.)
    speeds = [np.linalg.norm(derivative(endpoint, t, 1.e-5)) for t in (0., .01, np.pi/8)]
    print(f"Periodic launches, first return and velocity choices, largest error {max(errors):.2e}")
    print("Endpoint speeds at t = 0, 0.01, pi/8:", np.round(speeds, 7))
    if branches != {0, 1} or not np.isfinite(errors).all() or max(errors) > 2.e-8:
        raise ArithmeticError("Periodic velocity construction failed")
    if abs(speeds[0]-1) > 1.e-8 or min(speeds[1:]) <= 1.00001:
        raise ArithmeticError("A launch at the limiting mass persisted under the speed cap")


def check_orbits():
    errors = []
    oval = []
    wrong = []
    points, dv = quadrature()
    for scale in (.3, 1., 2.7):
        field = magnetic(scale, 5., points/scale)
        energy = .5*(field*field).sum(axis=0) @ dv/scale**3
        errors.append(abs(energy/(25*scale*np.pi**2)-1))
        # The meridian at m/r = 1. The ellipse and the wrong mass agree at t = 0.
        mass = scale
        matrix = np.array([[1., 1.], [-1., 1.]])/np.sqrt(2)

        def meridian(t):
            return np.array([np.cos(mass*t), 0., np.sin(mass*t)])/scale

        for t in np.linspace(0, 2*np.pi/mass, 65):
            x = meridian(t)
            tangent = derivative(meridian, t, 1.e-4/mass)
            wave = mixed_wave(matrix, mass, t, scale*x)
            errors.extend([speed_deficit_root(wave), abs(tangent @ velocity(wave)),
                           abs(np.linalg.norm(tangent)-1),
                           abs(np.linalg.norm(magnetic(scale, 5., x))/mass**2-5)])
            y = x.copy()
            y[0] += .05*(1/scale-x[0])
            oval.append(speed_deficit_root(mixed_wave(matrix, mass, t, scale*y)))
            wrong.append(speed_deficit_root(mixed_wave(matrix, 2*mass, t, scale*x)))
        for angle in np.linspace(0, 2*np.pi, 16, endpoint=False):
            radius = np.sqrt(2)+np.cos(angle)
            mass = scale/(2*radius)
            for t in np.linspace(0, np.pi/mass, 9):
                x = swept(2*mass, t, angle)/scale
                errors.extend([speed_deficit_root(column(mass, t, scale*x)),
                               abs(np.linalg.norm(magnetic(scale, 5., x))/mass**2-10)])
    print(f"Two field levels, energy and meridian, largest error {max(errors):.2e}")
    print(f"Rejected controls, peak deficits {max(oval):.3f} (oval), {max(wrong):.3f} (wrong mass)")
    if not np.isfinite(errors+oval+wrong).all() or max(errors) > 1.e-9:
        raise ArithmeticError("Field levels or energy failed")
    if max(oval[::65]+wrong[::65]) > 1.e-12 or max(oval) < .02 or max(wrong) < .9:
        raise ArithmeticError("An isolated spot was mistaken for a track")


if __name__ == "__main__":
    check_location()
    check_sliding()
    check_tracer()
    check_local_field()
    check_periodic_launch()
    check_orbits()
